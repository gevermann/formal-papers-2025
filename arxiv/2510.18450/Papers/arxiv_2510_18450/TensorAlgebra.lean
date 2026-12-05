module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.TensorAlgebraCommutator
public import Papers.arxiv_2510_18450.TransformSupport

/-!
# Trace-Free Decomposition, Spatial Tensor Adjointness, and Spacetime Slices

This module establishes:

1. Constructive smoothness- and compact-support-preserving trace-free decomposition of symmetric
   spacetime tensors with respect to `JOp` and `symProd (minkowskiTensor n (1 / c))`
   (`invComboCLM`, `decompPotCLM`, `decompTraceFreeCLM`, `decompose_tensor`,
   `IsSmoothCompactSymTensor.decompose`).
2. The spatial Hermitian inner product `tensorInner`, adjointness of `symProdDelta` and
   `contractDelta` (and their iterates `symProdDeltaPow`, `contractDeltaPow`), and the
   spacetime-to-spatial slice map `spacetimeToSpatialSlice` with its binomial expansion and
   trace-contraction identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace

section TraceFreeDecomposition

/-- Diagonal commutator coefficient $C_r = \binom{r + 2}{2}^{-1} (n + 2r + 1)$ appearing in the
repaired commutator between `JOp` and `symProd (minkowskiTensor n (1 / c))` at rank `r`. -/
def commCoeffCR (n r : ℕ) : ℝ :=
  (Nat.choose (r + 2) 2 : ℝ)⁻¹ * (n + 2 * r + 1 : ℝ)

/-- Function-level unfolding of `commCoeffCR`. -/
lemma commCoeffCR_def (n r : ℕ) :
    commCoeffCR n r = (Nat.choose (r + 2) 2 : ℝ)⁻¹ * (n + 2 * r + 1 : ℝ) := by rfl

theorem commCoeffCR_pos (n r : ℕ) : 0 < commCoeffCR n r := by
  rw [commCoeffCR_def]
  have hchoose : (0 : ℝ) < Nat.choose (r + 2) 2 := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ r + 2)
  positivity

/-- Lower-order commutator coefficient $D_r = \binom{r + 2}{2}^{-1} \binom{r}{2}$ (zero when
`r < 2`). -/
def commCoeffDR (r : ℕ) : ℝ :=
  if r < 2 then 0 else (Nat.choose (r + 2) 2 : ℝ)⁻¹ * (Nat.choose r 2 : ℝ)

/-- Function-level unfolding of `commCoeffDR`. -/
lemma commCoeffDR_def (r : ℕ) :
    commCoeffDR r =
      if r < 2 then 0 else (Nat.choose (r + 2) 2 : ℝ)⁻¹ * (Nat.choose r 2 : ℝ) := by rfl

theorem commCoeffDR_nonneg (r : ℕ) : 0 ≤ commCoeffDR r := by
  rw [commCoeffDR_def]; split_ifs <;> positivity

theorem commCoeffDR_add_two (r : ℕ) :
    commCoeffDR (r + 2) = (Nat.choose (r + 4) 2 : ℝ)⁻¹ * (Nat.choose (r + 2) 2 : ℝ) := by
  rw [commCoeffDR_def]; split_ifs with h <;> [omega; rfl]

/-- Continuous `ℂ`-linear inverse of
`h ↦ (a : ℂ) • JOp n c r (symProd (minkowskiTensor n (1 / c)) h) + (b : ℂ) • h` on
`SymmetricTensorSpace (Spacetime n) r` whenever `0 ≤ a`, `0 ≤ b`, `0 < a + b`, and `c ≠ 0`. -/
def invComboCLM (n : ℕ) (c : ℝ) :
    (r : ℕ) → ℝ → ℝ → ((Spacetime n) [×r]→L[ℝ] ℂ) →L[ℂ] ((Spacetime n) [×r]→L[ℝ] ℂ)
  | 0, a, b => (a * commCoeffCR n 0 + b : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _
  | 1, a, b => (a * commCoeffCR n 1 + b : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _
  | r' + 2, a, b =>
    let β : ℝ := a * commCoeffCR n (r' + 2) + b
    let α : ℝ := a * commCoeffDR (r' + 2)
    (β : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ _ -
      (α : ℂ) • (symProdCLM r' (minkowskiTensor n (1 / c))).comp
        ((invComboCLM n c r' α β).comp (JOpCLM n c r')))

@[simp] theorem invComboCLM_zero_apply (n : ℕ) (c a b : ℝ) (h : (Spacetime n) [×0]→L[ℝ] ℂ) :
    invComboCLM n c 0 a b h = (a * commCoeffCR n 0 + b : ℂ)⁻¹ • h := by simp [invComboCLM]

@[simp] theorem invComboCLM_one_apply (n : ℕ) (c a b : ℝ) (h : (Spacetime n) [×1]→L[ℝ] ℂ) :
    invComboCLM n c 1 a b h = (a * commCoeffCR n 1 + b : ℂ)⁻¹ • h := by simp [invComboCLM]

@[simp]
theorem invComboCLM_add_two_apply (n : ℕ) (c : ℝ) (r' : ℕ) (a b : ℝ)
    (h : (Spacetime n) [×(r' + 2)]→L[ℝ] ℂ) :
    invComboCLM n c (r' + 2) a b h =
      ((a * commCoeffCR n (r' + 2) + b : ℝ) : ℂ)⁻¹ •
        (h - ((a * commCoeffDR (r' + 2) : ℝ) : ℂ) •
          symProd (minkowskiTensor n (1 / c))
            (invComboCLM n c r' (a * commCoeffDR (r' + 2)) (a * commCoeffCR n (r' + 2) + b)
              (JOp n c r' h))) := by
  simp only [invComboCLM, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, symProdCLM_apply, JOpCLM_apply]

theorem invComboCLM_mem_symmetricTensorSpace {n : ℕ} (c : ℝ) :
    ∀ {r : ℕ} (a b : ℝ) {h : (Spacetime n) [×r]→L[ℝ] ℂ},
      h ∈ SymmetricTensorSpace (Spacetime n) r →
      invComboCLM n c r a b h ∈ SymmetricTensorSpace (Spacetime n) r := by
  intro r a b h hh
  rcases r with _ | _ | r'
  · rw [invComboCLM_zero_apply]; exact Submodule.smul_mem _ _ hh
  · rw [invComboCLM_one_apply]; exact Submodule.smul_mem _ _ hh
  · rw [invComboCLM_add_two_apply]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hh
      (Submodule.smul_mem _ _ (symProd_mem_symmetricTensorSpace _ _)))

private lemma beta_pos_of_nonneg {n r : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : 0 < a * commCoeffCR n r + b := by
  have hcr : 0 < commCoeffCR n r := commCoeffCR_pos n r
  by_cases ha0 : a = 0
  · subst ha0; linarith
  · have hmul : 0 < a * commCoeffCR n r := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hcr
    linarith

private lemma JOp_symProd_minkowski_zero_one_commCoeff {n r : ℕ} (hr : r ≤ 1) {c : ℝ}
    (hc : c ≠ 0) {h : (Spacetime n) [×r]→L[ℝ] ℂ}
    (hh : h ∈ SymmetricTensorSpace (Spacetime n) r) :
    JOp n c r (symProd (minkowskiTensor n (1 / c)) h) = (commCoeffCR n r : ℂ) • h := by
  rw [JOp_symProd_minkowski_zero_one hr hc hh, commCoeffCR_def]; push_cast; rfl

private lemma JOp_symProd_combo_add_two {n r' : ℕ} {c : ℝ} (hc : c ≠ 0) (a b : ℝ)
    {h : (Spacetime n) [×(r' + 2)]→L[ℝ] ℂ}
    (hh : h ∈ SymmetricTensorSpace (Spacetime n) (r' + 2)) :
    (a : ℂ) • JOp n c (r' + 2) (symProd (minkowskiTensor n (1 / c)) h) + (b : ℂ) • h =
      ((a * commCoeffDR (r' + 2) : ℝ) : ℂ) •
        symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) +
      ((a * commCoeffCR n (r' + 2) + b : ℝ) : ℂ) • h := by
  rw [JOp_symProd_minkowski_commutator hc hh]
  have hdr : ((commCoeffDR (r' + 2) : ℝ) : ℂ) =
      (Nat.choose (r' + 4) 2 : ℂ)⁻¹ * (Nat.choose (r' + 2) 2 : ℂ) := by
    rw [commCoeffDR_add_two]; push_cast; rfl
  have hcr : ((commCoeffCR n (r' + 2) : ℝ) : ℂ) =
      (Nat.choose (r' + 4) 2 : ℂ)⁻¹ * (n + 2 * (r' + 2) + 1 : ℂ) := by
    rw [commCoeffCR_def]; push_cast; ring
  rw [smul_add, smul_smul, smul_smul, ← hdr, ← hcr, add_assoc]
  congr 1
  · push_cast; rfl
  · rw [← add_smul]; push_cast; rfl

private lemma L_invComboCLM_le_one {n r : ℕ} (hr : r ≤ 1) {c : ℝ} (hc : c ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {h : (Spacetime n) [×r]→L[ℝ] ℂ} (hh : h ∈ SymmetricTensorSpace (Spacetime n) r) :
    (a : ℂ) • JOp n c r (symProd (minkowskiTensor n (1 / c)) (invComboCLM n c r a b h)) +
      (b : ℂ) • invComboCLM n c r a b h = h := by
  have hβne : (a : ℂ) * (commCoeffCR n r : ℂ) + (b : ℂ) ≠ 0 := by
    exact_mod_cast (beta_pos_of_nonneg (n := n) (r := r) ha hb hab).ne'
  have hinv : invComboCLM n c r a b h = (a * commCoeffCR n r + b : ℂ)⁻¹ • h := by
    rcases r with _ | _ | r' <;>
      [exact invComboCLM_zero_apply n c a b h; exact invComboCLM_one_apply n c a b h; omega]
  rw [hinv, symProd_smul, JOp_smul, JOp_symProd_minkowski_zero_one_commCoeff hr hc hh,
    smul_smul, smul_smul, smul_smul, ← add_smul]
  have hcoeff : (a : ℂ) * ((a : ℂ) * (commCoeffCR n r : ℂ) + (b : ℂ))⁻¹ *
      (commCoeffCR n r : ℂ) +
      (b : ℂ) * ((a : ℂ) * (commCoeffCR n r : ℂ) + (b : ℂ))⁻¹ = 1 := by field_simp [hβne]
  rw [hcoeff, one_smul]

theorem L_invComboCLM_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ∀ {r : ℕ} {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a + b →
      ∀ {h : (Spacetime n) [×r]→L[ℝ] ℂ},
        h ∈ SymmetricTensorSpace (Spacetime n) r →
        (a : ℂ) • JOp n c r (symProd (minkowskiTensor n (1 / c)) (invComboCLM n c r a b h)) +
          (b : ℂ) • invComboCLM n c r a b h = h := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro a b ha hb hab h hh
    rcases r with _ | _ | r'
    · exact L_invComboCLM_le_one (by omega) hc ha hb hab hh
    · exact L_invComboCLM_le_one (by omega) hc ha hb hab hh
    · set β : ℝ := a * commCoeffCR n (r' + 2) + b
      set α : ℝ := a * commCoeffDR (r' + 2)
      have hβpos : 0 < β := beta_pos_of_nonneg ha hb hab
      have hαnn : 0 ≤ α := mul_nonneg ha (commCoeffDR_nonneg (r' + 2))
      have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβpos.ne'
      set w := invComboCLM n c r' α β (JOp n c r' h)
      have hih : (α : ℂ) • JOp n c r' (symProd (minkowskiTensor n (1 / c)) w) +
          (β : ℂ) • w = JOp n c r' h :=
        ih r' (by omega) hαnn hβpos.le (by linarith) (JOp_mem_symmetricTensorSpace n c r' hh)
      rw [invComboCLM_add_two_apply]
      change (a : ℂ) • JOp n c (r' + 2) (symProd (minkowskiTensor n (1 / c))
          ((β : ℂ)⁻¹ • (h - (α : ℂ) • symProd (minkowskiTensor n (1 / c)) w))) +
        (b : ℂ) • ((β : ℂ)⁻¹ • (h - (α : ℂ) • symProd (minkowskiTensor n (1 / c)) w)) = h
      rw [symProd_smul, JOp_smul, smul_comm (a : ℂ) (β : ℂ)⁻¹, smul_comm (b : ℂ) (β : ℂ)⁻¹,
        ← smul_add, ← symProdCLM_apply, map_sub, symProdCLM_apply, symProdCLM_apply,
        ← JOpCLM_apply, map_sub, JOpCLM_apply, JOpCLM_apply, smul_sub, smul_sub]
      have hL1 := JOp_symProd_combo_add_two hc a b hh
      have hL2 : (a : ℂ) • JOp n c (r' + 2) (symProd (minkowskiTensor n (1 / c))
            ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) w)) +
          (b : ℂ) • ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) w) =
          (α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) := by
        rw [symProd_smul, JOp_smul, smul_comm (a : ℂ) (α : ℂ), smul_comm (b : ℂ) (α : ℂ),
          ← smul_add, JOp_symProd_combo_add_two hc a b (symProd_mem_symmetricTensorSpace _ w),
          ← symProd_smul, ← symProd_smul, ← symProd_add, hih]
      have hsub : ((a : ℂ) • JOp n c (r' + 2) (symProd (minkowskiTensor n (1 / c)) h) -
          (a : ℂ) • JOp n c (r' + 2) (symProd (minkowskiTensor n (1 / c))
            ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) w))) +
          ((b : ℂ) • h - (b : ℂ) • ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) w)) =
          (β : ℂ) • h := by
        rw [sub_add_sub_comm, hL1, hL2]; dsimp only [α, β]; abel
      rw [hsub, smul_smul, inv_mul_cancel₀ hβne, one_smul]

private lemma invComboCLM_L_le_one {n r : ℕ} (hr : r ≤ 1) {c : ℝ} (hc : c ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {h : (Spacetime n) [×r]→L[ℝ] ℂ} (hh : h ∈ SymmetricTensorSpace (Spacetime n) r) :
    invComboCLM n c r a b
      ((a : ℂ) • JOp n c r (symProd (minkowskiTensor n (1 / c)) h) + (b : ℂ) • h) = h := by
  have hβne : (a : ℂ) * (commCoeffCR n r : ℂ) + (b : ℂ) ≠ 0 := by
    exact_mod_cast (beta_pos_of_nonneg (n := n) (r := r) ha hb hab).ne'
  have hinv : ∀ u, invComboCLM n c r a b u = (a * commCoeffCR n r + b : ℂ)⁻¹ • u := fun u ↦ by
    rcases r with _ | _ | r' <;>
      [exact invComboCLM_zero_apply n c a b u; exact invComboCLM_one_apply n c a b u; omega]
  rw [JOp_symProd_minkowski_zero_one_commCoeff hr hc hh, smul_smul, ← add_smul, hinv, smul_smul,
    inv_mul_cancel₀ hβne, one_smul]

theorem invComboCLM_L_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ∀ {r : ℕ} {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a + b →
      ∀ {h : (Spacetime n) [×r]→L[ℝ] ℂ},
        h ∈ SymmetricTensorSpace (Spacetime n) r →
        invComboCLM n c r a b
          ((a : ℂ) • JOp n c r (symProd (minkowskiTensor n (1 / c)) h) + (b : ℂ) • h) = h := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro a b ha hb hab h hh
    rcases r with _ | _ | r'
    · exact invComboCLM_L_le_one (by omega) hc ha hb hab hh
    · exact invComboCLM_L_le_one (by omega) hc ha hb hab hh
    · set β : ℝ := a * commCoeffCR n (r' + 2) + b
      set α : ℝ := a * commCoeffDR (r' + 2)
      have hβpos : 0 < β := beta_pos_of_nonneg ha hb hab
      have hαnn : 0 ≤ α := mul_nonneg ha (commCoeffDR_nonneg (r' + 2))
      have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβpos.ne'
      rw [JOp_symProd_combo_add_two hc a b hh, invComboCLM_add_two_apply]
      have hJL : JOp n c r'
          ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) + (β : ℂ) • h) =
          (α : ℂ) • JOp n c r' (symProd (minkowskiTensor n (1 / c)) (JOp n c r' h)) +
            (β : ℂ) • JOp n c r' h := by rw [JOp_add, JOp_smul, JOp_smul]
      have hw : invComboCLM n c r' α β
          (JOp n c r' ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) +
            (β : ℂ) • h)) = JOp n c r' h := by
        rw [hJL]
        exact ih r' (by omega) hαnn hβpos.le (by linarith) (JOp_mem_symmetricTensorSpace n c r' hh)
      change (β : ℂ)⁻¹ • (((α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) +
          (β : ℂ) • h) - (α : ℂ) • symProd (minkowskiTensor n (1 / c)) (invComboCLM n c r' α β
            (JOp n c r' ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) +
              (β : ℂ) • h)))) = h
      rw [hw, show ((α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) + (β : ℂ) • h) -
          (α : ℂ) • symProd (minkowskiTensor n (1 / c)) (JOp n c r' h) = (β : ℂ) • h by abel,
        smul_smul, inv_mul_cancel₀ hβne, one_smul]

/-- Continuous `ℂ`-linear map version of `JOpSub`. -/
def JOpSubCLM (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((Spacetime n) [×(m - 2)]→L[ℝ] ℂ) :=
  (JOpCLM n c (m - 2)).comp (domDomCongrCLM (finCongr (by omega : m = m - 2 + 2)))

@[simp]
theorem JOpSubCLM_apply (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (u : (Spacetime n) [×m]→L[ℝ] ℂ) :
    JOpSubCLM n c hm u = JOpSub n c hm u := by
  rw [JOpSubCLM, ContinuousLinearMap.comp_apply, domDomCongrCLM_apply, JOpCLM_apply, JOpSub_def]

/-- Continuous `ℂ`-linear map version of `symProdSub`. -/
def symProdSubCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (hm : 2 ≤ m) (v : E [×2]→L[ℝ] ℂ) :
    (E [×(m - 2)]→L[ℝ] ℂ) →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  (domDomCongrCLM (finCongr (by omega : m - 2 + 2 = m))).comp (symProdCLM (m - 2) v)

@[simp]
theorem symProdSubCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (hm : 2 ≤ m) (v : E [×2]→L[ℝ] ℂ) (u : E [×(m - 2)]→L[ℝ] ℂ) :
    symProdSubCLM hm v u = symProdSub hm v u := by
  rw [symProdSubCLM, ContinuousLinearMap.comp_apply, symProdCLM_apply, domDomCongrCLM_apply,
    symProdSub_def]

/-- Constructive continuous `ℂ`-linear potential map `f ↦ u` for the trace-free decomposition
`f = A + symProdSub hm (minkowskiTensor n (1 / c)) u`. -/
def decompPotCLM (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((Spacetime n) [×(m - 2)]→L[ℝ] ℂ) :=
  (invComboCLM n c (m - 2) 1 0).comp (JOpSubCLM n c hm)

/-- Constructive continuous `ℂ`-linear trace-free projection `f ↦ A` with `JOpSub n c hm A = 0`. -/
def decompTraceFreeCLM (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((Spacetime n) [×m]→L[ℝ] ℂ) :=
  ContinuousLinearMap.id ℂ _ - (symProdSubCLM hm (minkowskiTensor n (1 / c))).comp
    (decompPotCLM n c hm)

theorem JOpSub_symProdSub {n m : ℕ} (hm : 2 ≤ m) (c : ℝ) (v : (Spacetime n) [×2]→L[ℝ] ℂ)
    (u : (Spacetime n) [×(m - 2)]→L[ℝ] ℂ) :
    JOpSub n c hm (symProdSub hm v u) = JOp n c (m - 2) (symProd v u) := by
  rw [JOpSub_def]; congr 1; ext x
  simp only [ContinuousMultilinearMap.domDomCongr_apply, symProdSub_apply]
  exact congrArg (symProd v u) (funext fun i ↦ congrArg x (Fin.ext rfl))

theorem decompPotCLM_mem_symmetricTensorSpace {n m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    {f : (Spacetime n) [×m]→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m) :
    decompPotCLM n c hm f ∈ SymmetricTensorSpace (Spacetime n) (m - 2) := by
  rw [decompPotCLM, ContinuousLinearMap.comp_apply, JOpSubCLM_apply]
  exact invComboCLM_mem_symmetricTensorSpace c 1 0 (JOpSub_mem_symmetricTensorSpace n c hm hf)

theorem decompTraceFreeCLM_mem_symmetricTensorSpace {n m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    {f : (Spacetime n) [×m]→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m) :
    decompTraceFreeCLM n c hm f ∈ SymmetricTensorSpace (Spacetime n) m := by
  rw [decompTraceFreeCLM, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, symProdSubCLM_apply]
  exact Submodule.sub_mem _ hf (symProdSub_mem_symmetricTensorSpace hm _ _)

theorem decompTraceFreeCLM_add_symProdSub_decompPotCLM {n m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    (f : (Spacetime n) [×m]→L[ℝ] ℂ) :
    decompTraceFreeCLM n c hm f +
        symProdSub hm (minkowskiTensor n (1 / c)) (decompPotCLM n c hm f) = f := by
  rw [decompTraceFreeCLM, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, symProdSubCLM_apply]
  abel

theorem JOpSub_decompTraceFreeCLM {n m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m]→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m) :
    JOpSub n c hm (decompTraceFreeCLM n c hm f) = 0 := by
  rw [decompTraceFreeCLM, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, symProdSubCLM_apply]
  have hsub :
      JOpSub n c hm (f - symProdSub hm (minkowskiTensor n (1 / c)) (decompPotCLM n c hm f)) =
        JOpSub n c hm f -
          JOpSub n c hm (symProdSub hm (minkowskiTensor n (1 / c)) (decompPotCLM n c hm f)) := by
    rw [← JOpSubCLM_apply, map_sub, JOpSubCLM_apply, JOpSubCLM_apply]
  rw [hsub, JOpSub_symProdSub, sub_eq_zero]
  have hL := L_invComboCLM_eq hc (n := n) (r := m - 2) (a := 1) (b := 0)
    zero_le_one le_rfl (by norm_num) (JOpSub_mem_symmetricTensorSpace n c hm hf)
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero] at hL
  simpa [decompPotCLM] using hL.symm

theorem decompose_tensor_unique {n m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c ≠ 0)
    {A A' : (Spacetime n) [×m]→L[ℝ] ℂ} {u u' : (Spacetime n) [×(m - 2)]→L[ℝ] ℂ}
    (hu : u ∈ SymmetricTensorSpace (Spacetime n) (m - 2))
    (hu' : u' ∈ SymmetricTensorSpace (Spacetime n) (m - 2))
    (hJA : JOpSub n c hm A = 0) (hJA' : JOpSub n c hm A' = 0)
    (heq : A' + symProdSub hm (minkowskiTensor n (1 / c)) u' =
      A + symProdSub hm (minkowskiTensor n (1 / c)) u) :
    A' = A ∧ u' = u := by
  have hdiff : A' - A = symProdSub hm (minkowskiTensor n (1 / c)) (u - u') := by
    rw [← symProdSubCLM_apply, map_sub, symProdSubCLM_apply, symProdSubCLM_apply, sub_eq_iff_eq_add]
    calc A' = A' + symProdSub hm (minkowskiTensor n (1 / c)) u' -
            symProdSub hm (minkowskiTensor n (1 / c)) u' := by abel
      _ = symProdSub hm (minkowskiTensor n (1 / c)) u -
            symProdSub hm (minkowskiTensor n (1 / c)) u' + A := by rw [heq]; abel
  have hJdiff : JOpSub n c hm (A' - A) = 0 := by
    rw [← JOpSubCLM_apply, map_sub, JOpSubCLM_apply, JOpSubCLM_apply, hJA', hJA, sub_zero]
  rw [hdiff, JOpSub_symProdSub] at hJdiff
  have hL := invComboCLM_L_eq hc (n := n) (r := m - 2) (a := 1) (b := 0)
    zero_le_one le_rfl (by norm_num) (Submodule.sub_mem _ hu hu')
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero] at hL
  rw [hJdiff, map_zero] at hL
  have hu_eq : u' = u := (sub_eq_zero.mp hL.symm).symm
  subst hu_eq
  exact ⟨add_right_cancel heq, rfl⟩

/-- Pointwise constructive trace-free decomposition for a symmetric spacetime `m`-tensor
(`m ≥ 2`). -/
theorem decompose_tensor {n m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m]→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m) :
    ∃ (A : (Spacetime n) [×m]→L[ℝ] ℂ) (u : (Spacetime n) [×(m - 2)]→L[ℝ] ℂ),
      A ∈ SymmetricTensorSpace (Spacetime n) m ∧
      u ∈ SymmetricTensorSpace (Spacetime n) (m - 2) ∧
      f = A + symProdSub hm (minkowskiTensor n (1 / c)) u ∧
      JOpSub n c hm A = 0 ∧
      ∀ (A' : (Spacetime n) [×m]→L[ℝ] ℂ) (u' : (Spacetime n) [×(m - 2)]→L[ℝ] ℂ),
        A' ∈ SymmetricTensorSpace (Spacetime n) m →
        u' ∈ SymmetricTensorSpace (Spacetime n) (m - 2) →
        f = A' + symProdSub hm (minkowskiTensor n (1 / c)) u' →
        JOpSub n c hm A' = 0 →
        A' = A ∧ u' = u := by
  refine ⟨decompTraceFreeCLM n c hm f, decompPotCLM n c hm f,
    decompTraceFreeCLM_mem_symmetricTensorSpace hm c hf,
    decompPotCLM_mem_symmetricTensorSpace hm c hf,
    (decompTraceFreeCLM_add_symProdSub_decompPotCLM hm c f).symm,
    JOpSub_decompTraceFreeCLM hm hc hf, fun A' u' _ hu' hdec' hJA' ↦ ?_⟩
  exact decompose_tensor_unique hm hc
    (decompPotCLM_mem_symmetricTensorSpace hm c hf) hu'
    (JOpSub_decompTraceFreeCLM hm hc hf) hJA'
    (hdec'.symm.trans (decompTraceFreeCLM_add_symProdSub_decompPotCLM hm c f).symm)

/-- Smoothness- and compact-support-preserving trace-free decomposition on
`IsSmoothCompactSymTensor n m f` (`m ≥ 2`). -/
theorem IsSmoothCompactSymTensor.decompose {n m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c ≠ 0)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) :
    ∃ (A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
      (u : Spacetime n → (Spacetime n) [×(m - 2)]→L[ℝ] ℂ),
      IsSmoothCompactSymTensor n m A ∧
      IsSmoothCompactSymTensor n (m - 2) u ∧
      (∀ tx, f tx = A tx + symProdSub hm (minkowskiTensor n (1 / c)) (u tx)) ∧
      (∀ tx, JOpSub n c hm (A tx) = 0) ∧
      ∀ (A' : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
        (u' : Spacetime n → (Spacetime n) [×(m - 2)]→L[ℝ] ℂ),
        (∀ tx, A' tx ∈ SymmetricTensorSpace (Spacetime n) m) →
        (∀ tx, u' tx ∈ SymmetricTensorSpace (Spacetime n) (m - 2)) →
        (∀ tx, f tx = A' tx + symProdSub hm (minkowskiTensor n (1 / c)) (u' tx)) →
        (∀ tx, JOpSub n c hm (A' tx) = 0) →
        A' = A ∧ u' = u := by
  let A : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ := fun tx ↦ decompTraceFreeCLM n c hm (f tx)
  let u : Spacetime n → (Spacetime n) [×(m - 2)]→L[ℝ] ℂ := fun tx ↦ decompPotCLM n c hm (f tx)
  have hA : IsSmoothCompactSymTensor n m A :=
    { contDiff := ((decompTraceFreeCLM n c hm).restrictScalars ℝ).contDiff.comp hf.contDiff
      hasCompactSupport := hf.hasCompactSupport.comp_left (decompTraceFreeCLM n c hm).map_zero
      sym := fun tx ↦ decompTraceFreeCLM_mem_symmetricTensorSpace hm c (hf.sym tx) }
  have hu : IsSmoothCompactSymTensor n (m - 2) u :=
    { contDiff := ((decompPotCLM n c hm).restrictScalars ℝ).contDiff.comp hf.contDiff
      hasCompactSupport := hf.hasCompactSupport.comp_left (decompPotCLM n c hm).map_zero
      sym := fun tx ↦ decompPotCLM_mem_symmetricTensorSpace hm c (hf.sym tx) }
  refine ⟨A, u, hA, hu,
    fun tx ↦ (decompTraceFreeCLM_add_symProdSub_decompPotCLM hm c (f tx)).symm,
    fun tx ↦ JOpSub_decompTraceFreeCLM hm hc (hf.sym tx),
    fun A' u' _ hu' hdec' hJA' ↦ ?_⟩
  have hpt : ∀ tx, A' tx = A tx ∧ u' tx = u tx := fun tx ↦
    decompose_tensor_unique hm hc (hu.sym tx) (hu' tx)
      (JOpSub_decompTraceFreeCLM hm hc (hf.sym tx)) (hJA' tx)
      ((hdec' tx).symm.trans (decompTraceFreeCLM_add_symProdSub_decompPotCLM hm c (f tx)).symm)
  exact ⟨funext fun tx ↦ (hpt tx).1, funext fun tx ↦ (hpt tx).2⟩

end TraceFreeDecomposition

section SpatialInnerAndAdjointness

/-- Frobenius Hermitian inner product on multilinear forms over `EuclideanSpace ℝ (Fin d)`. -/
def tensorInner {d m : ℕ} (u v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) : ℂ :=
  ∑ idx : Fin m → Fin d, tensorComp u idx * star (tensorComp v idx)

/-- Function-level unfolding of `tensorInner`. -/
lemma tensorInner_def {d m : ℕ} (u : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u = fun v ↦
      ∑ idx : Fin m → Fin d, tensorComp u idx * star (tensorComp v idx) := by rfl

@[simp]
theorem tensorInner_apply {d m : ℕ} (u v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u v = ∑ idx : Fin m → Fin d, tensorComp u idx * star (tensorComp v idx) := by rfl

theorem tensorInner_zero_left {d m : ℕ} (v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner (0 : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) v = 0 := by simp [tensorInner]

theorem tensorInner_zero_right {d m : ℕ} (u : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u (0 : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) = 0 := by simp [tensorInner]

theorem tensorInner_add_left {d m : ℕ} (u₁ u₂ v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner (u₁ + u₂) v = tensorInner u₁ v + tensorInner u₂ v := by
  simp [tensorInner, add_mul, Finset.sum_add_distrib]

theorem tensorInner_add_right {d m : ℕ} (u v₁ v₂ : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u (v₁ + v₂) = tensorInner u v₁ + tensorInner u v₂ := by
  simp [tensorInner, mul_add, Finset.sum_add_distrib]

theorem tensorInner_sum_left {d m : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ)
    (v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner (∑ i ∈ s, u i) v = ∑ i ∈ s, tensorInner (u i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorInner_add_left, ih]

theorem tensorInner_sum_right {d m : ℕ} {ι : Type*} (s : Finset ι)
    (u : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ)
    (v : ι → (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u (∑ i ∈ s, v i) = ∑ i ∈ s, tensorInner u (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorInner_add_right, ih]

theorem tensorInner_smul_left {d m : ℕ} (a : ℂ)
    (u v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner (a • u) v = a * tensorInner u v := by
  simp [tensorInner, mul_assoc, Finset.mul_sum]

theorem tensorInner_smul_right {d m : ℕ} (a : ℂ)
    (u v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u (a • v) = star a * tensorInner u v := by
  simp only [tensorInner_apply, tensorComp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorInner_conj_symm {d m : ℕ} (u v : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    star (tensorInner u v) = tensorInner v u := by simp [tensorInner, mul_comm]

theorem tensorInner_self_im {d m : ℕ} (u : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    (tensorInner u u).im = 0 := by
  simp only [tensorInner_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem tensorInner_self_re_nonneg {d m : ℕ} (u : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    0 ≤ (tensorInner u u).re := by
  simp only [tensorInner_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun idx _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add]
  nlinarith [sq_nonneg (tensorComp u idx).re, sq_nonneg (tensorComp u idx).im]

theorem tensorInner_self_eq_zero_iff {d m : ℕ} (u : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorInner u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ tensorComp_ext (funext fun idx ↦ ?_), by rintro rfl; simp⟩
  have hre : ∑ idx : Fin m → Fin d,
      ((tensorComp u idx).re ^ 2 + (tensorComp u idx).im ^ 2) = 0 := by
    have h0 := congrArg Complex.re h
    simp only [tensorInner_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.zero_re] at h0
    simp_rw [← sq] at h0; exact h0
  have hidx := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hre
    idx (Finset.mem_univ idx)
  have hre0 : (tensorComp u idx).re = 0 := by nlinarith [sq_nonneg (tensorComp u idx).im]
  have him0 : (tensorComp u idx).im = 0 := by nlinarith [sq_nonneg (tensorComp u idx).re]
  rw [tensorComp_zero, Pi.zero_apply]
  exact Complex.ext hre0 him0

theorem tensorInner_domDomCongr {d m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (u v : (EuclideanSpace ℝ (Fin d)) [×m₁]→L[ℝ] ℂ) :
    tensorInner (u.domDomCongr e) (v.domDomCongr e) = tensorInner u v := by
  simp only [tensorInner_apply, tensorComp_apply, ContinuousMultilinearMap.domDomCongr_apply]
  let φ : (Fin m₂ → Fin d) ≃ (Fin m₁ → Fin d) :=
    { toFun := fun idx i ↦ idx (e i), invFun := fun idx j ↦ idx (e.symm j),
      left_inv := fun idx ↦ funext fun j ↦ by simp,
      right_inv := fun idx ↦ funext fun i ↦ by simp }
  exact Fintype.sum_equiv φ _ _ fun _ ↦ rfl

theorem tensorInner_domDomCongr_left {d m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (u : (EuclideanSpace ℝ (Fin d)) [×m₂]→L[ℝ] ℂ)
    (v : (EuclideanSpace ℝ (Fin d)) [×m₁]→L[ℝ] ℂ) :
    tensorInner u (v.domDomCongr e) = tensorInner (u.domDomCongr e.symm) v := by
  have hv : (v.domDomCongr e).domDomCongr e.symm = v := by
    ext x
    rw [ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg v (funext fun i ↦ congrArg x (e.symm_apply_apply i))
  rw [← tensorInner_domDomCongr e.symm u (v.domDomCongr e), hv]

private def finAddTwoEquiv (n m : ℕ) :
    (Fin (m + 2) → Fin n) ≃ (Fin m → Fin n) × Fin n × Fin n where
  toFun idx := (fun j ↦ idx (Fin.castAdd 2 j), idx (Fin.natAdd m 0), idx (Fin.natAdd m 1))
  invFun q := snoc2 q.1 q.2.1 q.2.2
  left_inv idx := funext fun i ↦ by
    dsimp only; by_cases hi : i.1 < m
    · rw [show i = Fin.castAdd 2 ⟨i.1, hi⟩ from Fin.ext rfl, snoc2_castAdd]
    · by_cases h0 : i.1 = m
      · rw [show i = Fin.natAdd m 0 from Fin.ext (by simp [h0]), snoc2_natAdd_zero]
      · rw [show i = Fin.natAdd m 1 from Fin.ext (by simp; omega), snoc2_natAdd_one]
  right_inv q := by
    rcases q with ⟨idx₀, a, b⟩; dsimp only
    exact Prod.ext (funext fun j ↦ snoc2_castAdd idx₀ a b j)
      (Prod.ext (snoc2_natAdd_zero idx₀ a b) (snoc2_natAdd_one idx₀ a b))

/-- Adjointness of `symProdDelta` and `contractDelta` under `tensorInner` for symmetric
`u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2)`. -/
theorem tensorInner_symProdDelta_right {n m : ℕ}
    {u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ}
    (hu : u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2))
    (w : (SpaceVec n) [×m]→L[ℝ] ℂ) :
    tensorInner u (symProdDelta w) = tensorInner (contractDelta u) w := by
  rw [tensorInner_apply]
  have hsymProd : ∀ idx : Fin (m + 2) → Fin n,
      star (tensorComp (symProdDelta w) idx) = ((Nat.factorial (m + 2) : ℂ)⁻¹) *
        ∑ π : Equiv.Perm (Fin (m + 2)),
          star (tensorComp w (fun j ↦ idx (π (Fin.castAdd 2 j)))) *
            (if idx (π (Fin.natAdd m 0)) = idx (π (Fin.natAdd m 1)) then (1 : ℂ) else 0) := by
    intro idx; rw [tensorComp_apply, symProdDelta_apply, symProd_apply]
    simp only [star_mul', star_inv₀, star_natCast, star_sum]
    congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hpair : (fun j : Fin 2 ↦ EuclideanSpace.single (idx (π (Fin.natAdd m j))) (1 : ℝ)) =
        ![EuclideanSpace.single (idx (π (Fin.natAdd m 0))) (1 : ℝ),
          EuclideanSpace.single (idx (π (Fin.natAdd m 1))) (1 : ℝ)] := by
      ext j i; fin_cases j <;> rfl
    rw [show (fun j : Fin m ↦ EuclideanSpace.single (idx (π (Fin.castAdd 2 j))) (1 : ℝ)) =
        fun j ↦ EuclideanSpace.single ((fun j ↦ idx (π (Fin.castAdd 2 j))) j) (1 : ℝ) from rfl,
      ← tensorComp_apply, hpair, euclideanDelta_basis]
    split_ifs <;> simp
  simp_rw [hsymProd, mul_left_comm (tensorComp u _) ((Nat.factorial (m + 2) : ℂ)⁻¹)]
  rw [← Finset.mul_sum]
  have hconst : ∀ π : Equiv.Perm (Fin (m + 2)),
      (∑ idx : Fin (m + 2) → Fin n, tensorComp u idx *
        (star (tensorComp w (fun j ↦ idx (π (Fin.castAdd 2 j)))) *
          (if idx (π (Fin.natAdd m 0)) = idx (π (Fin.natAdd m 1)) then (1 : ℂ) else 0))) =
        tensorInner (contractDelta u) w := by
    intro π
    let ePerm : (Fin (m + 2) → Fin n) ≃ (Fin (m + 2) → Fin n) :=
      { toFun := fun idx i ↦ idx (π i), invFun := fun idx' i ↦ idx' (π⁻¹ i),
        left_inv := fun idx ↦ funext fun i ↦ by simp,
        right_inv := fun idx' ↦ funext fun i ↦ by simp }
    rw [Fintype.sum_equiv ePerm _ (fun idx' ↦ tensorComp u idx' *
        (star (tensorComp w (fun j ↦ idx' (Fin.castAdd 2 j))) *
          (if idx' (Fin.natAdd m 0) = idx' (Fin.natAdd m 1) then (1 : ℂ) else 0)))
      (fun idx ↦ by rw [show ePerm idx = idx ∘ π from rfl, tensorComp_sym_iff.mp hu π idx]; rfl)]
    rw [Fintype.sum_equiv (finAddTwoEquiv n m) _
      (fun q : (Fin m → Fin n) × Fin n × Fin n ↦ tensorComp u (snoc2 q.1 q.2.1 q.2.2) *
        (star (tensorComp w q.1) * (if q.2.1 = q.2.2 then (1 : ℂ) else 0)))
      (fun idx' ↦ by
        have hsnoc : snoc2 ((finAddTwoEquiv n m) idx').1 ((finAddTwoEquiv n m) idx').2.1
            ((finAddTwoEquiv n m) idx').2.2 = idx' := (finAddTwoEquiv n m).left_inv idx'
        rw [hsnoc]; rfl)]
    rw [Fintype.sum_prod_type]; dsimp only; simp_rw [Fintype.sum_prod_type]; rw [tensorInner_apply]
    refine Finset.sum_congr rfl fun idx₀ _ ↦ ?_
    have hcollapse : (∑ a : Fin n, ∑ b : Fin n, tensorComp u (snoc2 idx₀ a b) *
          (star (tensorComp w idx₀) * (if a = b then (1 : ℂ) else 0))) =
        (∑ a : Fin n, tensorComp u (snoc2 idx₀ a a)) * star (tensorComp w idx₀) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hb; simp [hb.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hcollapse, contractDelta_tensorComp_apply]
  have hinner : (∑ idx : Fin (m + 2) → Fin n, tensorComp u idx * ∑ π : Equiv.Perm (Fin (m + 2)),
        star (tensorComp w (fun j ↦ idx (π (Fin.castAdd 2 j)))) *
          (if idx (π (Fin.natAdd m 0)) = idx (π (Fin.natAdd m 1)) then (1 : ℂ) else 0)) =
      (Nat.factorial (m + 2) : ℂ) * tensorInner (contractDelta u) w := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ ↦ hconst π, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))),
    one_mul]

/-- Iterated spatial symmetric product $i_\delta^q$ on spatial symmetric tensors. -/
def symProdDeltaPow (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ}, (SpaceVec n [×m]→L[ℝ] ℂ) → (SpaceVec n [×(m + 2 * q)]→L[ℝ] ℂ)
  | 0, _, u => u
  | q + 1, _, u => symProdDelta (symProdDeltaPow n q u)

/-- Iterated spatial trace contraction $j_\delta^q$ on spatial symmetric tensors. -/
def contractDeltaPow (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ}, (SpaceVec n [×(m + 2 * q)]→L[ℝ] ℂ) → (SpaceVec n [×m]→L[ℝ] ℂ)
  | 0, _, u => u
  | q + 1, _, u => contractDeltaPow n q (contractDelta u)

@[simp] theorem symProdDeltaPow_zero (n m : ℕ) (u : SpaceVec n [×m]→L[ℝ] ℂ) :
    symProdDeltaPow n 0 u = u := by rw [symProdDeltaPow]

@[simp] theorem symProdDeltaPow_succ (n q m : ℕ) (u : SpaceVec n [×m]→L[ℝ] ℂ) :
    symProdDeltaPow n (q + 1) u = symProdDelta (symProdDeltaPow n q u) := by rw [symProdDeltaPow]

@[simp] theorem contractDeltaPow_zero (n m : ℕ) (u : SpaceVec n [×m]→L[ℝ] ℂ) :
    contractDeltaPow n 0 u = u := by rw [contractDeltaPow]

@[simp] theorem contractDeltaPow_succ (n q m : ℕ)
    (u : SpaceVec n [×(m + 2 * (q + 1))]→L[ℝ] ℂ) :
    contractDeltaPow n (q + 1) u = contractDeltaPow n q (contractDelta u) := by
  rw [contractDeltaPow]

theorem symProdDeltaPow_add (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} (u₁ u₂ : SpaceVec n [×m]→L[ℝ] ℂ),
      symProdDeltaPow n q (u₁ + u₂) = symProdDeltaPow n q u₁ + symProdDeltaPow n q u₂
  | 0, _, _, _ => by simp
  | q + 1, _, u₁, u₂ => by simp [symProdDeltaPow_add n q u₁ u₂, symProdDelta_add]

theorem symProdDeltaPow_smul (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} (a : ℂ) (u : SpaceVec n [×m]→L[ℝ] ℂ),
      symProdDeltaPow n q (a • u) = a • symProdDeltaPow n q u
  | 0, _, _, _ => by simp
  | q + 1, _, a, u => by simp [symProdDeltaPow_smul n q a u, symProdDelta_smul]

theorem contractDeltaPow_add (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} (u₁ u₂ : SpaceVec n [×(m + 2 * q)]→L[ℝ] ℂ),
      contractDeltaPow n q (u₁ + u₂) = contractDeltaPow n q u₁ + contractDeltaPow n q u₂
  | 0, _, _, _ => by simp
  | q + 1, _, u₁, u₂ => by simp [contractDelta_add, contractDeltaPow_add n q]

theorem contractDeltaPow_smul (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} (a : ℂ) (u : SpaceVec n [×(m + 2 * q)]→L[ℝ] ℂ),
      contractDeltaPow n q (a • u) = a • contractDeltaPow n q u
  | 0, _, _, _ => by simp
  | q + 1, _, a, u => by simp [contractDelta_smul, contractDeltaPow_smul n q]

theorem symProdDeltaPow_mem_symmetricTensorSpace (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} {u : SpaceVec n [×m]→L[ℝ] ℂ},
      u ∈ SymmetricTensorSpace (SpaceVec n) m →
      symProdDeltaPow n q u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2 * q)
  | 0, _, _, hu => hu
  | q + 1, _, u, _ => by
    rw [symProdDeltaPow_succ]; exact symProdDelta_mem_symmetricTensorSpace (symProdDeltaPow n q u)

theorem contractDeltaPow_mem_symmetricTensorSpace (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} {u : SpaceVec n [×(m + 2 * q)]→L[ℝ] ℂ},
      u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2 * q) →
      contractDeltaPow n q u ∈ SymmetricTensorSpace (SpaceVec n) m
  | 0, _, _, hu => hu
  | q + 1, _, _, hu => by
    rw [contractDeltaPow_succ]
    exact contractDeltaPow_mem_symmetricTensorSpace n q (contractDelta_mem_symmetricTensorSpace hu)

theorem tensorInner_symProdDeltaPow_right (n : ℕ) :
    ∀ (q : ℕ) {m : ℕ} {u : SpaceVec n [×(m + 2 * q)]→L[ℝ] ℂ},
      u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2 * q) →
      ∀ (w : SpaceVec n [×m]→L[ℝ] ℂ),
        tensorInner u (symProdDeltaPow n q w) = tensorInner (contractDeltaPow n q u) w
  | 0, _, _, _, _ => by simp
  | q + 1, _, _, hu, w => by
    rw [symProdDeltaPow_succ, contractDeltaPow_succ, tensorInner_symProdDelta_right hu]
    exact tensorInner_symProdDeltaPow_right n q (contractDelta_mem_symmetricTensorSpace hu) w

theorem symProdDelta_apply_of_norm_one {n m : ℕ} (u : SpaceVec n [×m]→L[ℝ] ℂ)
    {ω : SpaceVec n} (hω : ‖ω‖ = 1) :
    symProdDelta u (fun _ ↦ ω) = u (fun _ ↦ ω) := by
  have hdelta : euclideanDelta n ![ω, ω] = 1 := by
    rw [euclideanDelta_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnorm : ∑ i : Fin n, ω i * ω i = 1 := by
      have hsq : ‖ω‖ ^ 2 = ∑ i : Fin n, ‖ω i‖ ^ 2 := EuclideanSpace.norm_sq_eq ω
      rw [hω, one_pow] at hsq
      refine (hsq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)).symm
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hcast : ∑ i : Fin n, (ω i : ℂ) * (ω i : ℂ) = ((∑ i : Fin n, ω i * ω i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hnorm, Complex.ofReal_one]
  rw [symProdDelta_apply, symProd_apply]
  have hvec : (fun _ : Fin 2 ↦ ω) = ![ω, ω] := by ext j; fin_cases j <;> rfl
  have hsum : (∑ _π : Equiv.Perm (Fin (m + 2)), u (fun _ ↦ ω) * euclideanDelta n (fun _ ↦ ω)) =
      (Nat.factorial (m + 2) : ℂ) * u (fun _ ↦ ω) := by
    rw [hvec, hdelta, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ π : Equiv.Perm (Fin (m + 2)),
      u (fun j ↦ (fun _ ↦ ω) (π (Fin.castAdd 2 j))) *
        euclideanDelta n (fun j ↦ (fun _ ↦ ω) (π (Fin.natAdd m j)))) =
      ∑ _π : Equiv.Perm (Fin (m + 2)), u (fun _ ↦ ω) * euclideanDelta n (fun _ ↦ ω) from rfl,
    hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))),
    one_mul]

theorem symProdDeltaPow_apply_of_norm_one {n : ℕ} :
    ∀ (q : ℕ) {m : ℕ} (u : SpaceVec n [×m]→L[ℝ] ℂ) {ω : SpaceVec n},
      ‖ω‖ = 1 → symProdDeltaPow n q u (fun _ ↦ ω) = u (fun _ ↦ ω)
  | 0, _, u, _, _ => by rw [symProdDeltaPow_zero]; rfl
  | q + 1, _, u, ω, hω => by
    rw [symProdDeltaPow_succ]
    exact (symProdDelta_apply_of_norm_one (symProdDeltaPow n q u) hω).trans
      (symProdDeltaPow_apply_of_norm_one q u hω)

end SpatialInnerAndAdjointness

section SpacetimeToSpatialSlice

private def spatialSliceInput {n m : ℕ} (l : ℕ) (v : Fin l → SpaceVec n) :
    Fin m → Spacetime n :=
  fun j ↦ if h : j.1 < l then lightDirLinearCLM n (v ⟨j.1, h⟩) else EuclideanSpace.single 0 1

private lemma spatialSliceInput_update {n m l : ℕ} [DecidableEq (Fin l)] (hl : l ≤ m)
    (v : Fin l → SpaceVec n) (i : Fin l) (w : SpaceVec n) :
    spatialSliceInput (n := n) (m := m) l (Function.update v i w) =
      Function.update (spatialSliceInput (n := n) (m := m) l v)
        ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩ (lightDirLinearCLM n w) := by
  ext j
  by_cases h : j.1 < l <;> by_cases hj : j = ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩
  · subst hj; simp [spatialSliceInput, h]
  · have hne : (⟨j.1, h⟩ : Fin l) ≠ i := fun heq ↦
      hj (Fin.ext (congrArg Fin.val heq : j.1 = i.1))
    simp [spatialSliceInput, h, Function.update_of_ne hne, Function.update_of_ne hj]
  · exfalso; rw [hj] at h; exact h i.2
  · simp [spatialSliceInput, h, Function.update_of_ne hj]

private lemma norm_lightDirLinearCLM {n : ℕ} (w : SpaceVec n) :
    ‖lightDirLinearCLM n w‖ = ‖w‖ := by
  have hsq := norm_sq_lightDir 0 w
  rw [zero_pow two_ne_zero, zero_add] at hsq
  rw [lightDirLinearCLM_apply]; nlinarith [norm_nonneg (lightDir 0 w), norm_nonneg w]

private lemma prod_norm_spatialSliceInput {n m l : ℕ} (hl : l ≤ m) (v : Fin l → SpaceVec n) :
    (∏ j : Fin m, ‖spatialSliceInput (n := n) (m := m) l v j‖) = ∏ i : Fin l, ‖v i‖ := by
  let e : Fin m ≃ Fin (l + (m - l)) := finCongr (by omega : m = l + (m - l))
  rw [Fintype.prod_equiv e _
    (fun k ↦ ‖spatialSliceInput (n := n) (m := m) l v (e.symm k)‖) (fun _ ↦ by simp),
    Fin.prod_univ_add]
  have h1 : (∏ i : Fin l,
      ‖spatialSliceInput (n := n) (m := m) l v (e.symm (Fin.castAdd (m - l) i))‖) =
      ∏ i : Fin l, ‖v i‖ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : (e.symm (Fin.castAdd (m - l) i)).1 < l := i.2
    have hval : (⟨(e.symm (Fin.castAdd (m - l) i)).1, hi⟩ : Fin l) = i := Fin.ext rfl
    simp only [spatialSliceInput, hi, ↓reduceDIte, hval, norm_lightDirLinearCLM]
  have h2 : (∏ j : Fin (m - l),
      ‖spatialSliceInput (n := n) (m := m) l v (e.symm (Fin.natAdd l j))‖) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hj : ¬ (e.symm (Fin.natAdd l j)).1 < l := by
      simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    simp only [spatialSliceInput, hj, ↓reduceDIte, EuclideanSpace.single, PiLp.norm_single,
      norm_one]
  rw [h1, h2, mul_one]

/-- Restriction of a spacetime `m`-tensor `T` to `l` spatial arguments `(0, v_j)` and `m - l`
temporal basis vectors `e₀`, yielding the spatial component $A^{(l)}$. -/
def spacetimeToSpatialSlice {n m : ℕ} (l : ℕ) (hl : l ≤ m) (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    (SpaceVec n) [×l]→L[ℝ] ℂ where
  toFun v := T (spatialSliceInput (n := n) (m := m) l v)
  map_update_add' v i x y := by
    have hup := spatialSliceInput_update hl v i
    rw [hup (x + y), map_add, T.map_update_add, ← hup x, ← hup y]
  map_update_smul' v i a x := by
    have hup := spatialSliceInput_update hl v i
    rw [hup (a • x), map_smul, T.map_update_smul, ← hup x, RingHom.id_apply]
  cont := T.cont.comp (continuous_pi fun j ↦ by
    by_cases h : j.1 < l
    · simp only [spatialSliceInput, h, ↓reduceDIte]
      exact (lightDirLinearCLM n).continuous.comp (continuous_apply (⟨j.1, h⟩ : Fin l))
    · simp only [spatialSliceInput, h, ↓reduceDIte]; exact continuous_const)

lemma spacetimeToSpatialSlice_def {n m : ℕ} (l : ℕ) (hl : l ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    (spacetimeToSpatialSlice l hl T : (Fin l → SpaceVec n) → ℂ) =
      fun v ↦ T (fun j ↦ if h : j.1 < l
        then lightDirLinearCLM n (v ⟨j.1, h⟩) else EuclideanSpace.single 0 1) := by rfl

@[simp] theorem spacetimeToSpatialSlice_apply {n m : ℕ} (l : ℕ) (hl : l ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) (v : Fin l → SpaceVec n) :
    spacetimeToSpatialSlice l hl T v =
      T (fun j ↦ if h : j.1 < l
        then lightDirLinearCLM n (v ⟨j.1, h⟩) else EuclideanSpace.single 0 1) := by rfl

theorem spacetimeToSpatialSlice_zero {n m : ℕ} (l : ℕ) (hl : l ≤ m) :
    spacetimeToSpatialSlice l hl (0 : (Spacetime n) [×m]→L[ℝ] ℂ) = 0 := by ext v; simp

theorem spacetimeToSpatialSlice_add {n m : ℕ} (l : ℕ) (hl : l ≤ m)
    (T₁ T₂ : (Spacetime n) [×m]→L[ℝ] ℂ) :
    spacetimeToSpatialSlice l hl (T₁ + T₂) =
      spacetimeToSpatialSlice l hl T₁ + spacetimeToSpatialSlice l hl T₂ := by ext v; simp

theorem spacetimeToSpatialSlice_smul {n m : ℕ} (l : ℕ) (hl : l ≤ m) (a : ℂ)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    spacetimeToSpatialSlice l hl (a • T) = a • spacetimeToSpatialSlice l hl T := by ext v; simp

/-- Continuous `ℂ`-linear map version of `spacetimeToSpatialSlice`. -/
def spacetimeToSpatialSliceCLM (n m l : ℕ) (hl : l ≤ m) :
    ((Spacetime n) [×m]→L[ℝ] ℂ) →L[ℂ] ((SpaceVec n) [×l]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := spacetimeToSpatialSlice l hl, map_add' := spacetimeToSpatialSlice_add l hl,
      map_smul' := spacetimeToSpatialSlice_smul l hl } 1
    (fun T ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      change ‖T (spatialSliceInput (n := n) (m := m) l v)‖ ≤ 1 * ‖T‖ * ∏ i : Fin l, ‖v i‖
      rw [one_mul]
      exact (T.le_opNorm _).trans_eq (by rw [prod_norm_spatialSliceInput hl v]))

@[simp] theorem spacetimeToSpatialSliceCLM_apply (n m l : ℕ) (hl : l ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    spacetimeToSpatialSliceCLM n m l hl T = spacetimeToSpatialSlice l hl T := by
  simp [spacetimeToSpatialSliceCLM]

theorem spacetimeToSpatialSlice_domDomCongr {n m l₁ l₂ : ℕ} (hl₁ : l₁ ≤ m) (hl₂ : l₂ ≤ m)
    (hle : l₂ = l₁) (T : (Spacetime n) [×m]→L[ℝ] ℂ) :
    (spacetimeToSpatialSlice l₁ hl₁ T).domDomCongr (finCongr hle.symm) =
      spacetimeToSpatialSlice l₂ hl₂ T := by subst hle; ext v; simp

private def padZeroIdx {m n : ℕ} (l : ℕ) (idx : Fin l → Fin n) : Fin m → Fin (n + 1) :=
  fun j ↦ if h : j.1 < l then Fin.succ (idx ⟨j.1, h⟩) else 0

theorem spacetimeToSpatialSlice_tensorComp {n m l : ℕ} (hl : l ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) (idx : Fin l → Fin n) :
    tensorComp (spacetimeToSpatialSlice l hl T) idx =
      tensorComp T (fun j ↦ if h : j.1 < l then Fin.succ (idx ⟨j.1, h⟩) else 0) := by
  rw [tensorComp_apply, spacetimeToSpatialSlice_apply, tensorComp_apply]
  congr 1; ext j i; by_cases h : j.1 < l
  · simp only [h, ↓reduceDIte]; refine Fin.cases ?_ ?_ i <;> simp [EuclideanSpace.single]
  · simp only [h, ↓reduceDIte]

private lemma spacetimeToSpatialSlice_tensorComp_pad {n m l : ℕ} (hl : l ≤ m)
    (T : (Spacetime n) [×m]→L[ℝ] ℂ) (idx : Fin l → Fin n) :
    tensorComp (spacetimeToSpatialSlice l hl T) idx =
      tensorComp T (padZeroIdx (m := m) l idx) :=
  spacetimeToSpatialSlice_tensorComp hl T idx

theorem spacetimeToSpatialSlice_mem_symmetricTensorSpace {n m l : ℕ} (hl : l ≤ m)
    {T : (Spacetime n) [×m]→L[ℝ] ℂ} (hT : T ∈ SymmetricTensorSpace (Spacetime n) m) :
    spacetimeToSpatialSlice l hl T ∈ SymmetricTensorSpace (SpaceVec n) l := by
  rw [tensorComp_sym_iff]; intro σ idx
  rw [spacetimeToSpatialSlice_tensorComp_pad, spacetimeToSpatialSlice_tensorComp_pad]
  let σExt : Equiv.Perm (Fin m) :=
    { toFun := fun j ↦ if h : j.1 < l then ⟨(σ ⟨j.1, h⟩).1, lt_of_lt_of_le (σ _).2 hl⟩ else j
      invFun := fun j ↦
        if h : j.1 < l then ⟨(σ⁻¹ ⟨j.1, h⟩).1, lt_of_lt_of_le (σ⁻¹ _).2 hl⟩ else j
      left_inv := fun j ↦ by
        by_cases h : j.1 < l
        · have h' : (σ ⟨j.1, h⟩).1 < l := (σ ⟨j.1, h⟩).2; simp [h, h']
        · simp [h]
      right_inv := fun j ↦ by by_cases h : j.1 < l <;> simp [h] }
  have hcomp : padZeroIdx (m := m) l (idx ∘ σ) = padZeroIdx (m := m) l idx ∘ σExt := by
    ext j; by_cases h : j.1 < l <;> simp [padZeroIdx, h, σExt]
  rw [hcomp]; exact tensorComp_sym_iff.mp hT σExt (padZeroIdx l idx)

/-- Restricting a smooth compactly supported symmetric spacetime `m`-tensor field to spatial slice
`l ≤ m` at fixed time `t` yields a smooth compactly supported symmetric spatial `l`-tensor field. -/
theorem IsSmoothCompactSymTensor.spacetimeToSpatialSlice {n m l : ℕ} (hl : l ≤ m)
    {f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ}
    (hf : IsSmoothCompactSymTensor n m f) (t : ℝ) :
    IsSmoothCompactSpatialTensor n l
      (fun x ↦ Papers.arxiv_2510_18450.spacetimeToSpatialSlice l hl (f (lightDir t x))) := by
  refine ⟨((spacetimeToSpatialSliceCLM n m l hl).restrictScalars ℝ).contDiff.comp
      (hf.contDiff.comp (contDiff_lightDir t)), ?_,
    fun x ↦ spacetimeToSpatialSlice_mem_symmetricTensorSpace hl (hf.sym _)⟩
  obtain ⟨R, hR⟩ := hf.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime n)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpaceVec n) R)
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; rw [not_le] at hlt
  have hnorm : R < ‖lightDir t x‖ := by
    have hsq : ‖x‖ ^ 2 ≤ ‖lightDir t x‖ ^ 2 := by rw [norm_sq_lightDir]; linarith [sq_nonneg t]
    nlinarith [norm_nonneg x, norm_nonneg (lightDir t x)]
  have hf0 : f (lightDir t x) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have hb := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
  simp [hf0, spacetimeToSpatialSlice_zero] at hx

private lemma exists_perm_subset_lt_card {m : ℕ} (s : Finset (Fin m)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j : Fin m, σ j ∈ s ↔ j.1 < s.card := by
  classical
  have hl : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
  let eLt : { j : Fin m // j.1 < s.card } ≃ Fin s.card :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩, invFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hl⟩, k.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard1 : Fintype.card { j : Fin m // j.1 < s.card } = Fintype.card ↥s := by
    rw [Fintype.card_congr eLt, Fintype.card_fin, Fintype.card_coe]
  have hcard2 :
      Fintype.card { j : Fin m // ¬ j.1 < s.card } = Fintype.card { i : Fin m // i ∉ s } := by
    rw [Fintype.card_subtype_compl (fun j : Fin m ↦ j.1 < s.card),
      Fintype.card_subtype_compl (fun i : Fin m ↦ i ∈ s), hcard1]
  let e1 := Fintype.equivOfCardEq hcard1; let e2 := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (fun j : Fin m ↦ j.1 < s.card)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun i : Fin m ↦ i ∈ s)))
  refine ⟨σ, fun j ↦ ?_⟩; by_cases hj : j.1 < s.card
  · have hs := Equiv.sumCompl_symm_apply_of_pos (p := fun j : Fin m ↦ j.1 < s.card) hj
    rw [show σ j = (e1 ⟨j, hj⟩).1 by simp [σ, Equiv.trans_apply, hs]]
    exact ⟨fun _ ↦ hj, fun _ ↦ (e1 ⟨j, hj⟩).2⟩
  · have hs := Equiv.sumCompl_symm_apply_of_neg (p := fun j : Fin m ↦ j.1 < s.card) hj
    rw [show σ j = (e2 ⟨j, hj⟩).1 by simp [σ, Equiv.trans_apply, hs]]
    exact ⟨fun hm ↦ absurd hm (e2 ⟨j, hj⟩).2, fun hlt ↦ absurd hlt hj⟩

theorem apply_lightDir_eq_sum_spacetimeToSpatialSlice {n m : ℕ}
    {T : (Spacetime n) [×m]→L[ℝ] ℂ} (hT : T ∈ SymmetricTensorSpace (Spacetime n) m)
    (c : ℝ) (ω : SpaceVec n) :
    T (fun _ ↦ lightDir c ω) =
      ∑ l : Fin (m + 1), (Nat.choose m l.1 : ℂ) * (c : ℂ) ^ (m - l.1) *
        spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) T (fun _ ↦ ω) := by
  classical
  have hsplit : (fun _ : Fin m ↦ lightDir c ω) =
      (fun _ ↦ lightDirLinearCLM n ω) + (fun _ ↦ c • EuclideanSpace.single 0 (1 : ℝ)) := by
    ext j i; refine Fin.cases ?_ ?_ i <;> simp [EuclideanSpace.single]
  rw [hsplit, T.map_add_univ]
  have hsubset : ∀ s : Finset (Fin m),
      T (s.piecewise (fun _ ↦ lightDirLinearCLM n ω)
          (fun _ ↦ c • EuclideanSpace.single 0 (1 : ℝ))) =
        (c : ℂ) ^ (m - s.card) * spacetimeToSpatialSlice s.card
          ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m)) T (fun _ ↦ ω) := by
    intro s
    let coeff : Fin m → ℝ := fun i ↦ if i ∈ s then 1 else c
    let base : Fin m → Spacetime n :=
      fun i ↦ if i ∈ s then lightDirLinearCLM n ω else EuclideanSpace.single 0 (1 : ℝ)
    have hvec : s.piecewise (fun _ ↦ lightDirLinearCLM n ω)
        (fun _ ↦ c • EuclideanSpace.single 0 (1 : ℝ)) = fun i ↦ coeff i • base i := by
      ext i; by_cases hi : i ∈ s <;> simp [Finset.piecewise, coeff, base, hi]
    rw [hvec, T.map_smul_univ, Complex.real_smul]
    have hprod : (∏ i : Fin m, coeff i) = c ^ (m - s.card) := by
      simp only [coeff, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1; rw [Finset.filter_not, Finset.card_sdiff]; simp [Finset.card_univ, Fintype.card_fin]
    rw [hprod, Complex.ofReal_pow]; congr 1
    obtain ⟨σ, hσ_mem⟩ := exists_perm_subset_lt_card s
    have hcomp : base ∘ σ = spatialSliceInput (n := n) (m := m) s.card (fun _ ↦ ω) := by
      ext j; by_cases hj : j.1 < s.card
      · simp [base, spatialSliceInput, (hσ_mem j).mpr hj, hj]
      · have hm : σ j ∉ s := fun hmem ↦ hj ((hσ_mem j).mp hmem)
        simp [base, spatialSliceInput, hm, hj]
    rw [← (mem_symmetricTensorSpace_iff.mp hT) σ base, hcomp]; rfl
  simp_rw [hsubset]
  let g : Finset (Fin m) → Fin (m + 1) :=
    fun s ↦ ⟨s.card, Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m))⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show (Finset.univ.filter fun s : Finset (Fin m) ↦ g s = l) =
      Finset.powersetCard l.1 Finset.univ by ext s; simp [g, Fin.ext_iff, Finset.mem_powersetCard]]
  have hconst : ∀ s ∈ Finset.powersetCard l.1 (Finset.univ : Finset (Fin m)),
      (c : ℂ) ^ (m - s.card) * spacetimeToSpatialSlice s.card
          ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m)) T (fun _ ↦ ω) =
        (c : ℂ) ^ (m - l.1) *
          spacetimeToSpatialSlice l.1 (Nat.le_of_lt_succ l.isLt) T (fun _ ↦ ω) := by
    intro s hs; have hcard : s.card = l.1 := (Finset.mem_powersetCard.mp hs).2
    congr 1
    · rw [hcard]
    · rw [← spacetimeToSpatialSlice_domDomCongr
        ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m))
        (Nat.le_of_lt_succ l.isLt) hcard.symm T]
      simp [ContinuousMultilinearMap.domDomCongr_apply]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma card_filter_snoc {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) (w y : α) :
    (Finset.univ.filter fun i : Fin (k + 1) ↦
      (Fin.snoc (α := fun _ ↦ α) v w) i = y).card =
      (Finset.univ.filter fun i : Fin k ↦ v i = y).card + if w = y then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma card_filter_padZeroIdx {m n l : ℕ} (hl : l ≤ m) (idx : Fin l → Fin n)
    (y : Fin (n + 1)) :
    (Finset.univ.filter fun i : Fin m ↦ padZeroIdx (m := m) l idx i = y).card =
      (∑ j : Fin l, if Fin.succ (idx j) = y then 1 else 0) +
        (m - l) * if (0 : Fin (n + 1)) = y then 1 else 0 := by
  rw [Finset.card_filter]
  let e : Fin m ≃ Fin (l + (m - l)) := finCongr (by omega : m = l + (m - l))
  rw [Fintype.sum_equiv e (fun i ↦ if padZeroIdx (m := m) l idx i = y then 1 else 0)
    (fun k ↦ if padZeroIdx (m := m) l idx (e.symm k) = y then 1 else 0) (fun _ ↦ by simp),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (e.symm (Fin.castAdd (m - l) j)).1 < l := j.2
    have hval : (⟨(e.symm (Fin.castAdd (m - l) j)).1, hj⟩ : Fin l) = j := Fin.ext rfl
    simp [padZeroIdx, hj, hval]
  · have h2 : ∀ j : Fin (m - l),
        (if padZeroIdx (m := m) l idx (e.symm (Fin.natAdd l j)) = y then (1 : ℕ) else 0) =
          if (0 : Fin (n + 1)) = y then 1 else 0 := fun j ↦ by
      have hj : ¬ (e.symm (Fin.natAdd l j)).1 < l := by
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
      simp [padZeroIdx, hj]
    simp [h2]

private lemma card_filter_comp_finCongr {α : Type*} [DecidableEq α] {m k : ℕ} (h : m = k)
    (f : Fin k → α) (y : α) :
    (Finset.univ.filter fun i : Fin m ↦ (f ∘ finCongr h) i = y).card =
      (Finset.univ.filter fun j : Fin k ↦ f j = y).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (finCongr h) _ _ fun _ ↦ rfl

theorem contractDelta_spacetimeToSpatialSlice {n m l : ℕ} (hm : 2 ≤ m) (hl : l + 2 ≤ m)
    {c : ℝ} {T : (Spacetime n) [×m]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (Spacetime n) m) (hJT : JOpSub n c hm T = 0) :
    contractDelta (spacetimeToSpatialSlice (l + 2) hl T) =
      ((c : ℂ) ^ 2) • spacetimeToSpatialSlice l (by omega) T := by
  refine tensorComp_ext (funext fun idx ↦ ?_)
  rw [contractDelta_tensorComp_apply, tensorComp_smul, Pi.smul_apply, smul_eq_mul,
    spacetimeToSpatialSlice_tensorComp_pad]
  simp_rw [spacetimeToSpatialSlice_tensorComp_pad]
  have hmeq : m = m - 2 + 2 := by omega
  have hJ0 := congrFun (congrArg tensorComp hJT) (padZeroIdx (m := m - 2) l idx)
  rw [tensorComp_zero, Pi.zero_apply, JOpSub_def, JOp_tensorComp_apply] at hJ0
  have hdom : ∀ idx' : Fin (m - 2 + 2) → Fin (n + 1),
      tensorComp (T.domDomCongr (finCongr hmeq)) idx' =
        tensorComp T (idx' ∘ finCongr hmeq) := fun idx' ↦ by
    simp [tensorComp_apply, ContinuousMultilinearMap.domDomCongr_apply]
  simp_rw [hdom] at hJ0
  have hzero : tensorComp T ((Fin.snoc (Fin.snoc (padZeroIdx (m := m - 2) l idx) 0) 0) ∘
      finCongr hmeq) = tensorComp T (padZeroIdx (m := m) l idx) := by
    refine tensorComp_eq_of_fiber_card hT fun y ↦ ?_
    rw [card_filter_comp_finCongr hmeq, card_filter_snoc, card_filter_snoc,
      card_filter_padZeroIdx (by omega) idx y, card_filter_padZeroIdx (by omega) idx y,
      show m - l = m - 2 - l + 1 + 1 by omega]
    ring
  have hpTerm : ∀ p : Fin n,
      tensorComp T ((Fin.snoc (Fin.snoc (padZeroIdx (m := m - 2) l idx) (Fin.succ p))
          (Fin.succ p)) ∘ finCongr hmeq) =
        tensorComp T (padZeroIdx (m := m) (l + 2) (Fin.snoc (Fin.snoc idx p) p)) := fun p ↦ by
    refine tensorComp_eq_of_fiber_card hT fun y ↦ ?_
    rw [card_filter_comp_finCongr hmeq, card_filter_snoc, card_filter_snoc,
      card_filter_padZeroIdx (by omega) idx y, card_filter_padZeroIdx hl _ y]
    have hsum2 : (∑ j : Fin (l + 2),
        if Fin.succ ((Fin.snoc (Fin.snoc idx p) p : Fin (l + 2) → Fin n) j) = y
        then 1 else 0) =
        (∑ j : Fin l, if Fin.succ (idx j) = y then 1 else 0) +
          (if Fin.succ p = y then 1 else 0) + (if Fin.succ p = y then 1 else 0) := by
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum2, show m - 2 - l = m - (l + 2) by omega]; ring
  rw [hzero] at hJ0; simp_rw [hpTerm] at hJ0
  linear_combination hJ0

theorem contractDeltaPow_spacetimeToSpatialSlice {n m : ℕ} (hm : 2 ≤ m) {c : ℝ}
    {T : (Spacetime n) [×m]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (Spacetime n) m) (hJT : JOpSub n c hm T = 0) :
    ∀ (q l : ℕ) (hl : l + 2 * q ≤ m),
      contractDeltaPow n q (spacetimeToSpatialSlice (l + 2 * q) hl T) =
        ((c : ℂ) ^ (2 * q)) • spacetimeToSpatialSlice l (by omega) T
  | 0, l, hl => by simp
  | q + 1, l, hl => by
    have hstep : contractDelta (spacetimeToSpatialSlice (l + 2 * (q + 1)) hl T) =
        ((c : ℂ) ^ 2) • spacetimeToSpatialSlice (l + 2 * q) (by omega) T :=
      contractDelta_spacetimeToSpatialSlice hm (by omega) hT hJT
    rw [contractDeltaPow_succ, hstep, contractDeltaPow_smul,
      contractDeltaPow_spacetimeToSpatialSlice hm hT hJT q l (by omega), smul_smul, ← pow_add]
    congr 2; omega

/-- Orthogonality/nonnegativity killing lemma for spatial slices: if a nonnegative linear
combination of `i_\delta^j` applied to `spacetimeToSpatialSlice (r - 2j) T` vanishes and `J T = 0`
with `c ≠ 0`, then every strictly positive-coefficient slice vanishes. -/
theorem spacetimeToSpatialSlice_eq_zero_of_sum_symProdDeltaPow_eq_zero {n m r : ℕ} (hm : 2 ≤ m)
    (hrm : r ≤ m) {c : ℝ} (hc : c ≠ 0) {T : (Spacetime n) [×m]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (Spacetime n) m) (hJT : JOpSub n c hm T = 0)
    (a : Fin (r / 2 + 1) → ℝ) (ha_nonneg : ∀ j, 0 ≤ a j)
    (hsum : (∑ j : Fin (r / 2 + 1), ((a j : ℝ) : ℂ) •
        (symProdDeltaPow n j.1
          (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)).domDomCongr
          (finCongr (by omega : r - 2 * j.1 + 2 * j.1 = r))) = 0) :
    ∀ j : Fin (r / 2 + 1), 0 < a j → spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T = 0 := by
  let ur := spacetimeToSpatialSlice r hrm T
  let term : Fin (r / 2 + 1) → SpaceVec n [×r]→L[ℝ] ℂ := fun j ↦ ((a j : ℝ) : ℂ) •
    (symProdDeltaPow n j.1 (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)).domDomCongr
      (finCongr (by omega : r - 2 * j.1 + 2 * j.1 = r))
  have hinner0 : (∑ j : Fin (r / 2 + 1), tensorInner ur (term j)) = 0 := by
    rw [← tensorInner_sum_right, show (∑ j, term j) = 0 from hsum, tensorInner_zero_right]
  have hterm : ∀ j : Fin (r / 2 + 1),
      tensorInner ur (term j) = ((a j * c ^ (2 * j.1) : ℝ) : ℂ) *
        tensorInner (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)
          (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T) := fun j ↦ by
    dsimp only [term]
    rw [tensorInner_smul_right, tensorInner_domDomCongr_left, finCongr_symm,
      spacetimeToSpatialSlice_domDomCongr hrm (by omega) (by omega) T,
      tensorInner_symProdDeltaPow_right n j.1 (spacetimeToSpatialSlice_mem_symmetricTensorSpace
        (by omega) hT),
      contractDeltaPow_spacetimeToSpatialSlice hm hT hJT j.1 (r - 2 * j.1) (by omega),
      tensorInner_smul_left]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [hterm] at hinner0
  have hre0 : ∑ j : Fin (r / 2 + 1), a j * c ^ (2 * j.1) *
      (tensorInner (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)
        (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)).re = 0 := by
    have h := congrArg Complex.re hinner0
    rw [Complex.zero_re, Complex.re_sum] at h
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hzeroTerm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (ha_nonneg j) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg c) j.1))
      (tensorInner_self_re_nonneg _)).mp hre0
  intro j haj
  have hcpos : 0 < c ^ (2 * j.1) := by rw [pow_mul]; exact pow_pos (sq_pos_iff.mpr hc) j.1
  have hre : (tensorInner (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)
      (spacetimeToSpatialSlice (r - 2 * j.1) (by omega) T)).re = 0 :=
    (mul_eq_zero.mp (hzeroTerm j (Finset.mem_univ j))).resolve_left (mul_pos haj hcpos).ne'
  exact (tensorInner_self_eq_zero_iff _).mp (Complex.ext hre (tensorInner_self_im _))

theorem eq_zero_of_forall_spacetimeToSpatialSlice_eq_zero {n m : ℕ}
    {T : (Spacetime n) [×m]→L[ℝ] ℂ} (hT : T ∈ SymmetricTensorSpace (Spacetime n) m)
    (hslice : ∀ (l : ℕ) (hl : l ≤ m), spacetimeToSpatialSlice l hl T = 0) :
    T = 0 := by
  classical
  refine tensorComp_ext (funext fun idx ↦ ?_)
  let s : Finset (Fin m) := Finset.univ.filter fun i ↦ idx i ≠ 0
  let l := s.card
  have hl : l ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
  obtain ⟨σ, hσ_mem⟩ := exists_perm_subset_lt_card s
  let spatialIdx : Fin l → Fin n := fun k ↦
    Fin.pred (idx (σ ⟨k.1, lt_of_lt_of_le k.2 hl⟩))
      (Finset.mem_filter.mp ((hσ_mem _).mpr k.2)).2
  have hcomp : idx ∘ σ = padZeroIdx (m := m) l spatialIdx := by
    ext j; by_cases hj : j.1 < l
    · simp only [Function.comp_apply, padZeroIdx, hj, ↓reduceDIte, spatialIdx, Fin.succ_pred]
    · have h0 : idx (σ j) = 0 := by
        by_contra hne; exact hj ((hσ_mem j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp only [Function.comp_apply, padZeroIdx, hj, ↓reduceDIte, h0]
  rw [← tensorComp_sym_iff.mp hT σ idx, hcomp,
    ← spacetimeToSpatialSlice_tensorComp_pad hl T spatialIdx, hslice l hl, tensorComp_zero,
    Pi.zero_apply]
  simp

end SpacetimeToSpatialSlice

section SliceCommutativity

/-- Commutativity of `JOp` and `tensorSlice` on symmetric tensors. -/
theorem JOp_tensorSlice_comm {n m : ℕ} (c : ℝ)
    {T : (Spacetime n) [×(m + 3)]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (Spacetime n) (m + 3)) (p : Fin (n + 1)) :
    JOp n c m (tensorSlice T p) = tensorSlice (JOp n c (m + 1) T) p := by
  refine tensorComp_ext (funext fun idx ↦ ?_)
  have hsliceComp : ∀ {k : ℕ} (U : (Spacetime n) [×(k + 1)]→L[ℝ] ℂ) (q : Fin (n + 1))
      (idx' : Fin k → Fin (n + 1)),
      tensorComp (tensorSlice U q) idx' = tensorComp U (Fin.snoc idx' q) := fun U q idx' ↦ by
    rw [tensorComp_apply, tensorSlice_apply, snoc_single_eq, tensorComp_apply]
  rw [hsliceComp]; simp_rw [JOp_tensorComp_apply, hsliceComp]
  have hswap : ∀ (a b : Fin (n + 1)),
      tensorComp T (Fin.snoc (Fin.snoc (Fin.snoc idx a) b) p) =
        tensorComp T (Fin.snoc (Fin.snoc (Fin.snoc idx p) a) b) := fun a b ↦ by
    refine tensorComp_eq_of_fiber_card hT fun y ↦ ?_
    simp only [card_filter_snoc]; ring
  rw [hswap 0 0]; congr 1
  exact Finset.sum_congr rfl fun q _ ↦ hswap (Fin.succ q) (Fin.succ q)

/-- Commutativity of `JOpSub` and `tensorSlice` on symmetric tensors of rank `m + 3`. -/
theorem JOpSub_tensorSlice_comm {n m : ℕ} (c : ℝ)
    {T : (Spacetime n) [×(m + 3)]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (Spacetime n) (m + 3)) (p : Fin (n + 1)) :
    JOpSub n c (by omega : 2 ≤ m + 2) (tensorSlice T p) =
      tensorSlice (JOpSub n c (by omega : 2 ≤ m + 3) T) p := by
  rw [JOpSub_add_two, JOpSub_add_two]; exact JOp_tensorSlice_comm c hT p

end SliceCommutativity

end Papers.arxiv_2510_18450

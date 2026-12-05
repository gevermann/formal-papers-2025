module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.Permutations
public import Papers.arxiv_2502_13889.Clifford

/-!
# Section 5.3 (Part 1): Two-Block CSS Codes, Global Controlled Circuits, and Stabilizer Rules

This module formalizes the two-block CSS code construction, global depth-one controlled-`U`,
`CNOT(π)`, and `CZ(π)` circuits, the Section 5.3 worked example (`main.tex:985-1007`), Lemma
`lem:cu-perm-invariant` (`main.tex:1011-1020`), and the qudit stabilizer characterizations
(`main.tex:1030-1033, 1050-1055, 1061-1072`) of Guyot and Jaques, *On the Addressability Problem
on CSS Codes*.

## Main definitions and results

- `twoBlockCSSCode`, `logicalDim_twoBlockCSSCode`, `twoBlockLogicalBasis`: the disjoint
  two-block CSS code on `ι ⊕ ι` and its product logical basis.
- `globalCU`, `globalCNOT`, `globalCZ`: global depth-one `CU(π)`, `CNOT(π)`, and `CZ(π)` circuits.
- `exampleGlobalCNOTPerm`, `example_globalCNOT_four_qubits`: worked example (`main.tex:985-1007`).
- `globalCU_perm_invariant`, `globalCNOT_perm_invariant`, `globalCZ_perm_invariant`:
  Lemma `lem:cu-perm-invariant` (`main.tex:1011-1020`).
- `isLogicalOp_globalCNOT_iff`, `isLogicalOp_globalCZ_iff`: stabilizer characterizations over
  arbitrary finite fields `F` (covering the qudit Remark `main.tex:1061-1072`).
-/

open scoped InnerProductSpace Matrix BigOperators Nat
open InformationTheory Coding TauCeti

namespace Papers.arxiv_2502_13889

public section

/-! ### 1. Two-block CSS code on `ι ⊕ ι` and its product logical basis -/

section TwoBlockCSS

variable {F mX₁ mZ₁ mX₂ mZ₂ ι : Type*}
  [Field F] [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂] [Fintype ι]

/-- The disjoint two-block CSS code on `ι ⊕ ι` formed by placing `Q₁` on `Sum.inl` and `Q₂` on
`Sum.inr`. -/
def twoBlockCSSCode (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι) :
    CSSCode F (mX₁ ⊕ mX₂) (mZ₁ ⊕ mZ₂) (ι ⊕ ι) where
  hX := Matrix.fromBlocks Q₁.hX 0 0 Q₂.hX
  hZ := Matrix.fromBlocks Q₁.hZ 0 0 Q₂.hZ
  comm := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [Q₁.comm, Q₂.comm]

private lemma mem_generatedBy_fromBlocks_iff {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [Fintype r₂]
    (A : Matrix r₁ c₁ F) (B : Matrix r₂ c₂ F) (v : c₁ ⊕ c₂ → F) :
    v ∈ (Matrix.fromBlocks A 0 0 B).generatedBy ↔
      (v ∘ Sum.inl) ∈ A.generatedBy ∧ (v ∘ Sum.inr) ∈ B.generatedBy := by
  rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w ∘ Sum.inl, ?_⟩, ⟨w ∘ Sum.inr, ?_⟩⟩
    · ext j
      have hj := congrFun hw (Sum.inl j)
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hj
    · ext j
      have hj := congrFun hw (Sum.inr j)
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hj
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    ext x
    cases x with
    | inl j =>
      have hj := congrFun hw₁ j
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hj
    | inr j =>
      have hj := congrFun hw₂ j
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hj

private lemma mem_checkedBy_fromBlocks_iff {r₁ r₂ c₁ c₂ : Type*}
    [Fintype c₁] [Fintype c₂]
    (A : Matrix r₁ c₁ F) (B : Matrix r₂ c₂ F) (v : c₁ ⊕ c₂ → F) :
    v ∈ (Matrix.fromBlocks A 0 0 B).checkedBy ↔
      (v ∘ Sum.inl) ∈ A.checkedBy ∧ (v ∘ Sum.inr) ∈ B.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    constructor
    · ext i
      have hi := congrFun h (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hi
    · ext i
      have hi := congrFun h (Sum.inr i)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hi
  · rintro ⟨h₁, h₂⟩
    ext i
    cases i with
    | inl i₁ =>
      have hi := congrFun h₁ i₁
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hi
    | inr i₂ =>
      have hi := congrFun h₂ i₂
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hi

theorem mem_xStabilizer_twoBlock_iff (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (v : ι ⊕ ι → F) :
    v ∈ (twoBlockCSSCode Q₁ Q₂).xStabilizer ↔
      (v ∘ Sum.inl) ∈ Q₁.xStabilizer ∧ (v ∘ Sum.inr) ∈ Q₂.xStabilizer :=
  mem_generatedBy_fromBlocks_iff Q₁.hX Q₂.hX v

theorem mem_zStabilizer_twoBlock_iff (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (v : ι ⊕ ι → F) :
    v ∈ (twoBlockCSSCode Q₁ Q₂).zStabilizer ↔
      (v ∘ Sum.inl) ∈ Q₁.zStabilizer ∧ (v ∘ Sum.inr) ∈ Q₂.zStabilizer :=
  mem_generatedBy_fromBlocks_iff Q₁.hZ Q₂.hZ v

theorem mem_xCode_twoBlock_iff (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (v : ι ⊕ ι → F) :
    v ∈ (twoBlockCSSCode Q₁ Q₂).xCode ↔
      (v ∘ Sum.inl) ∈ Q₁.xCode ∧ (v ∘ Sum.inr) ∈ Q₂.xCode :=
  mem_checkedBy_fromBlocks_iff Q₁.hX Q₂.hX v

theorem mem_zCode_twoBlock_iff (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (v : ι ⊕ ι → F) :
    v ∈ (twoBlockCSSCode Q₁ Q₂).zCode ↔
      (v ∘ Sum.inl) ∈ Q₁.zCode ∧ (v ∘ Sum.inr) ∈ Q₂.zCode :=
  mem_checkedBy_fromBlocks_iff Q₁.hZ Q₂.hZ v

omit [Fintype ι] in
private lemma finrank_twoBlock_prod [Finite ι]
    {S₁ S₂ : Submodule F (ι → F)} {S : Submodule F (ι ⊕ ι → F)}
    (hS : ∀ v, v ∈ S ↔ (v ∘ Sum.inl) ∈ S₁ ∧ (v ∘ Sum.inr) ∈ S₂) :
    Module.finrank F S = Module.finrank F S₁ + Module.finrank F S₂ := by
  let e : S ≃ₗ[F] S₁ × S₂ :=
    { toFun := fun v ↦ (⟨v.1 ∘ Sum.inl, (hS v.1).mp v.2 |>.1⟩,
                        ⟨v.1 ∘ Sum.inr, (hS v.1).mp v.2 |>.2⟩)
      invFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, (hS _).mpr ⟨p.1.2, p.2.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by apply Subtype.ext; ext x; cases x <;> rfl
      right_inv := fun p ↦ by apply Prod.ext <;> apply Subtype.ext <;> ext i <;> rfl }
  rw [e.finrank_eq, Module.finrank_prod]

theorem logicalDim_twoBlockCSSCode (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι) :
    (twoBlockCSSCode Q₁ Q₂).logicalDim = Q₁.logicalDim + Q₂.logicalDim := by
  have hz : Module.finrank F (twoBlockCSSCode Q₁ Q₂).zCode =
      Module.finrank F Q₁.zCode + Module.finrank F Q₂.zCode :=
    finrank_twoBlock_prod (mem_zCode_twoBlock_iff Q₁ Q₂)
  have hx : Module.finrank F (twoBlockCSSCode Q₁ Q₂).xStabilizer =
      Module.finrank F Q₁.xStabilizer + Module.finrank F Q₂.xStabilizer :=
    finrank_twoBlock_prod (mem_xStabilizer_twoBlock_iff Q₁ Q₂)
  have h1 : Module.finrank F Q₁.xStabilizer ≤ Module.finrank F Q₁.zCode :=
    Submodule.finrank_mono Q₁.xStabilizer_le_zCode
  have h2 : Module.finrank F Q₂.xStabilizer ≤ Module.finrank F Q₂.zCode :=
    Submodule.finrank_mono Q₂.xStabilizer_le_zCode
  change Module.finrank F (twoBlockCSSCode Q₁ Q₂).zCode -
      Module.finrank F (twoBlockCSSCode Q₁ Q₂).xStabilizer =
    (Module.finrank F Q₁.zCode - Module.finrank F Q₁.xStabilizer) +
      (Module.finrank F Q₂.zCode - Module.finrank F Q₂.xStabilizer)
  omega

/-- Index equivalence
`Fin Q₁.logicalDim ⊕ Fin Q₂.logicalDim ≃ Fin (twoBlockCSSCode Q₁ Q₂).logicalDim`. -/
noncomputable def twoBlockLogicalEquiv (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι) :
    Fin Q₁.logicalDim ⊕ Fin Q₂.logicalDim ≃ Fin (twoBlockCSSCode Q₁ Q₂).logicalDim :=
  finSumFinEquiv.trans (finCongr (logicalDim_twoBlockCSSCode Q₁ Q₂).symm)

/-- Product CSS logical basis of `twoBlockCSSCode Q₁ Q₂` obtained from logical bases
`B₁` and `B₂`. -/
noncomputable def twoBlockLogicalBasis {Q₁ : CSSCode F mX₁ mZ₁ ι} {Q₂ : CSSCode F mX₂ mZ₂ ι}
    (B₁ : CSSLogicalBasis Q₁) (B₂ : CSSLogicalBasis Q₂) :
    CSSLogicalBasis (twoBlockCSSCode Q₁ Q₂) where
  xLog i := match (twoBlockLogicalEquiv Q₁ Q₂).symm i with
    | Sum.inl i₁ => Sum.elim (B₁.xLog i₁) 0
    | Sum.inr i₂ => Sum.elim 0 (B₂.xLog i₂)
  zLog i := match (twoBlockLogicalEquiv Q₁ Q₂).symm i with
    | Sum.inl i₁ => Sum.elim (B₁.zLog i₁) 0
    | Sum.inr i₂ => Sum.elim 0 (B₂.zLog i₂)
  xLog_mem i := by
    rw [mem_zCode_twoBlock_iff]
    cases (twoBlockLogicalEquiv Q₁ Q₂).symm i with
    | inl i₁ => exact ⟨B₁.xLog_mem i₁, Submodule.zero_mem _⟩
    | inr i₂ => exact ⟨Submodule.zero_mem _, B₂.xLog_mem i₂⟩
  zLog_mem i := by
    rw [mem_xCode_twoBlock_iff]
    cases (twoBlockLogicalEquiv Q₁ Q₂).symm i with
    | inl i₁ => exact ⟨B₁.zLog_mem i₁, Submodule.zero_mem _⟩
    | inr i₂ => exact ⟨Submodule.zero_mem _, B₂.zLog_mem i₂⟩
  dot_xLog_zLog i j := by
    cases hi : (twoBlockLogicalEquiv Q₁ Q₂).symm i with
    | inl i₁ =>
      cases hj : (twoBlockLogicalEquiv Q₁ Q₂).symm j with
      | inl j₁ =>
        have hdot : Sum.elim (B₁.xLog i₁) (0 : ι → F) ⬝ᵥ Sum.elim (B₁.zLog j₁) 0 =
            B₁.xLog i₁ ⬝ᵥ B₁.zLog j₁ := by
          simp [dotProduct, Fintype.sum_sum_type]
        have hiff : i = j ↔ i₁ = j₁ := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; exact (twoBlockLogicalEquiv Q₁ Q₂).symm.injective (hi.trans hj.symm)
        rw [hdot, B₁.dot_xLog_zLog, if_congr hiff.symm rfl rfl]
      | inr j₂ =>
        have hne : i ≠ j := by
          intro h; subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj
        simp [dotProduct, Fintype.sum_sum_type, hne]
    | inr i₂ =>
      cases hj : (twoBlockLogicalEquiv Q₁ Q₂).symm j with
      | inl j₁ =>
        have hne : i ≠ j := by
          intro h; subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj
        simp [dotProduct, Fintype.sum_sum_type, hne]
      | inr j₂ =>
        have hdot : Sum.elim (0 : ι → F) (B₂.xLog i₂) ⬝ᵥ Sum.elim 0 (B₂.zLog j₂) =
            B₂.xLog i₂ ⬝ᵥ B₂.zLog j₂ := by
          simp [dotProduct, Fintype.sum_sum_type]
        have hiff : i = j ↔ i₂ = j₂ := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; exact (twoBlockLogicalEquiv Q₁ Q₂).symm.injective (hi.trans hj.symm)
        rw [hdot, B₂.dot_xLog_zLog, if_congr hiff.symm rfl rfl]

omit [Field F] [Fintype ι] in
/-- Tensor product of two single-block states on `ι` inside `QuditSpace F (ι ⊕ ι)`. -/
noncomputable def twoBlockTensor (ψ₁ ψ₂ : QuditSpace F ι) :
    QuditSpace F (ι ⊕ ι) :=
  WithLp.toLp 2 (fun x : ι ⊕ ι → F ↦ ψ₁.ofLp (x ∘ Sum.inl) * ψ₂.ofLp (x ∘ Sum.inr))

omit [Field F] [Fintype ι] in
theorem twoBlockTensor_apply (ψ₁ ψ₂ : QuditSpace F ι) (x : ι ⊕ ι → F) :
    (twoBlockTensor ψ₁ ψ₂).ofLp x = ψ₁.ofLp (x ∘ Sum.inl) * ψ₂.ofLp (x ∘ Sum.inr) := by rfl

/-- On a two-block code, applying logical identities on each block via `Equiv.Perm.sumCongr π₁ π₂`
acts as a logical identity on `cssCodespace (twoBlockCSSCode Q₁ Q₂)`. -/
theorem permUnitary_sumCongr_logicalIdentity [Fintype F] [DecidableEq ι]
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    {π₁ π₂ : Equiv.Perm ι}
    (h₁ : IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary F π₁))
    (h₂ : IsUnitaryLogicalIdentity (cssCodespace Q₂) (permUnitary F π₂)) :
    IsUnitaryLogicalIdentity (cssCodespace (twoBlockCSSCode Q₁ Q₂))
      (permUnitary F (Equiv.Perm.sumCongr π₁ π₂)) := by
  classical
  have hcoset : ∀ (x₁ : ι → F) (x₂ : ι → F),
      cssCosetVector (twoBlockCSSCode Q₁ Q₂).xStabilizer (Sum.elim x₁ x₂) =
        twoBlockTensor (cssCosetVector Q₁.xStabilizer x₁) (cssCosetVector Q₂.xStabilizer x₂) := by
    intro x₁ x₂; ext y
    rw [twoBlockTensor_apply, Coding.cssCosetVector_def, Coding.cssCosetVector_def,
      Coding.cssCosetVector_def, mem_xStabilizer_twoBlock_iff]
    have hcard : Nat.card (twoBlockCSSCode Q₁ Q₂).xStabilizer =
        Nat.card Q₁.xStabilizer * Nat.card Q₂.xStabilizer := by
      let e : (twoBlockCSSCode Q₁ Q₂).xStabilizer ≃ Q₁.xStabilizer × Q₂.xStabilizer :=
        { toFun := fun v ↦
            (⟨v.1 ∘ Sum.inl, (mem_xStabilizer_twoBlock_iff Q₁ Q₂ v.1).mp v.2 |>.1⟩,
             ⟨v.1 ∘ Sum.inr, (mem_xStabilizer_twoBlock_iff Q₁ Q₂ v.1).mp v.2 |>.2⟩)
          invFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1,
            (mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨p.1.2, p.2.2⟩⟩
          left_inv := fun v ↦ by apply Subtype.ext; ext z; cases z <;> rfl
          right_inv := fun p ↦ by apply Prod.ext <;> apply Subtype.ext <;> ext i <;> rfl }
      rw [Nat.card_congr e, Nat.card_prod]
    have hsub1 : (y - Sum.elim x₁ x₂) ∘ Sum.inl = y ∘ Sum.inl - x₁ := by ext i; rfl
    have hsub2 : (y - Sum.elim x₁ x₂) ∘ Sum.inr = y ∘ Sum.inr - x₂ := by ext i; rfl
    rw [hsub1, hsub2, hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Complex.ofReal_mul, mul_inv]
    by_cases hp1 : y ∘ Sum.inl - x₁ ∈ Q₁.xStabilizer <;>
      by_cases hp2 : y ∘ Sum.inr - x₂ ∈ Q₂.xStabilizer <;>
      simp [hp1, hp2]
  have hperm_tensor : ∀ ψ₁ ψ₂ : QuditSpace F ι,
      permUnitary F (Equiv.Perm.sumCongr π₁ π₂) (twoBlockTensor ψ₁ ψ₂) =
        twoBlockTensor (permUnitary F π₁ ψ₁) (permUnitary F π₂ ψ₂) := by
    intro ψ₁ ψ₂; ext y
    rw [permUnitary_apply, twoBlockTensor_apply, twoBlockTensor_apply, permUnitary_apply,
      permUnitary_apply]
    rfl
  obtain ⟨B₁⟩ := exists_cssLogicalBasis Q₁
  obtain ⟨B₂⟩ := exists_cssLogicalBasis Q₂
  let B := twoBlockLogicalBasis B₁ B₂
  intro u hu
  let ψ := B.encode.symm ⟨u, hu⟩
  have hu_eq : u = (B.encode ψ : QuditSpace F (ι ⊕ ι)) := by simp [ψ]
  have hdecomp : ψ = ∑ v : Fin (twoBlockCSSCode Q₁ Q₂).logicalDim → F,
      ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
    ext v
    have h := map_sum
      (EuclideanSpace.projₗ v : QuditSpace F (Fin (twoBlockCSSCode Q₁ Q₂).logicalDim) →ₗ[ℂ] ℂ)
      (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
    change ψ.ofLp v = (EuclideanSpace.projₗ v) _
    rw [h]; simp [EuclideanSpace.projₗ]
  rw [hu_eq, hdecomp]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [B.encode_single v]
  let v₁ : Fin Q₁.logicalDim → F := fun i₁ ↦ v (twoBlockLogicalEquiv Q₁ Q₂ (Sum.inl i₁))
  let v₂ : Fin Q₂.logicalDim → F := fun i₂ ↦ v (twoBlockLogicalEquiv Q₁ Q₂ (Sum.inr i₂))
  have hx_eq : B.xComb v = Sum.elim (B₁.xComb v₁) (B₂.xComb v₂) := by
    ext z
    simp only [CSSLogicalBasis.xComb_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp (twoBlockLogicalEquiv Q₁ Q₂), Fintype.sum_sum_type]
    cases z with
    | inl j =>
      simp [B, twoBlockLogicalBasis, v₁]
    | inr j =>
      simp [B, twoBlockLogicalBasis, v₂]
  rw [hx_eq, hcoset, hperm_tensor]
  rw [← B₁.encode_single v₁, ← B₂.encode_single v₂]
  rw [h₁ _ (B₁.encode _).2, h₂ _ (B₂.encode _).2]

end TwoBlockCSS

/-! ### 2. Global controlled-`U`, global `CNOT`, and global `CZ` circuits -/

section GlobalCircuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Second-block slice of a two-block state `ψ : QuditSpace F (ι ⊕ ι)` at fixed control
assignment `x₁ : ι → F`. -/
noncomputable def twoBlockSliceRight {F : Type*} (x₁ : ι → F) (ψ : QuditSpace F (ι ⊕ ι)) :
    QuditSpace F ι :=
  WithLp.toLp 2 (fun x₂ : ι → F ↦ ψ.ofLp (Sum.elim x₁ x₂))

/-- **Section 5.3 Definition (`CU(π)`)** (`main.tex:1009-1010`):
Global depth-one controlled-`U` circuit between two binary `n`-qubit blocks, where physical qubit
`Sum.inl i` controls `U` on physical qubit `Sum.inr (π i)`. -/
noncomputable def globalCU (U : UnitaryOp (ZMod 2) (Fin 1)) (π : Equiv.Perm ι) :
    UnitaryOp (ZMod 2) (ι ⊕ ι) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun y : ι ⊕ ι → ZMod 2 ↦
        (tensorOneLocal (fun j ↦ if y (Sum.inl (π.symm j)) = 0 then gateI1 else U)
          (twoBlockSliceRight (y ∘ Sum.inl) ψ)).ofLp (y ∘ Sum.inr))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun y : ι ⊕ ι → ZMod 2 ↦
        (tensorOneLocal (fun j ↦ if y (Sum.inl (π.symm j)) = 0 then gateI1 else U.symm)
          (twoBlockSliceRight (y ∘ Sum.inl) ψ)).ofLp (y ∘ Sum.inr))
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext y
        have hs : twoBlockSliceRight (y ∘ Sum.inl) (ψ₁ + ψ₂) =
            twoBlockSliceRight (y ∘ Sum.inl) ψ₁ + twoBlockSliceRight (y ∘ Sum.inl) ψ₂ := by
          ext x₂; rfl
        change (tensorOneLocal _
          (twoBlockSliceRight (y ∘ Sum.inl) (ψ₁ + ψ₂))).ofLp (y ∘ Sum.inr) = _
        rw [hs, map_add]; rfl
      map_smul' := fun c ψ ↦ by
        ext y
        have hs : twoBlockSliceRight (y ∘ Sum.inl) (c • ψ) =
            c • twoBlockSliceRight (y ∘ Sum.inl) ψ := by ext x₂; rfl
        change (tensorOneLocal _ (twoBlockSliceRight (y ∘ Sum.inl) (c • ψ))).ofLp (y ∘ Sum.inr) = _
        rw [hs, map_smul]; rfl
      left_inv := fun ψ ↦ by
        ext y
        have hslice : twoBlockSliceRight (y ∘ Sum.inl)
            (WithLp.toLp 2 (fun z : ι ⊕ ι → ZMod 2 ↦
              (tensorOneLocal (fun j ↦ if z (Sum.inl (π.symm j)) = 0 then gateI1 else U)
                (twoBlockSliceRight (z ∘ Sum.inl) ψ)).ofLp (z ∘ Sum.inr))) =
            tensorOneLocal (fun j ↦ if y (Sum.inl (π.symm j)) = 0 then gateI1 else U)
              (twoBlockSliceRight (y ∘ Sum.inl) ψ) := by
          ext x₂; rfl
        change (tensorOneLocal _ _).ofLp (y ∘ Sum.inr) = ψ.ofLp y
        rw [hslice, ← compUnitary_apply, ← tensorOneLocal_comp]
        have hid : (fun j : ι ↦ compUnitary
            (if y (Sum.inl (π.symm j)) = 0 then gateI1 else U.symm)
            (if y (Sum.inl (π.symm j)) = 0 then gateI1 else U)) =
            fun _ ↦ LinearIsometryEquiv.refl ℂ _ := by
          ext j ψ₀ x₀
          by_cases h0 : y (Sum.inl (π.symm j)) = 0
          · simp [h0, gateI1_eq]
          · simp [h0]
        rw [hid, tensorOneLocal_refl]
        change ψ.ofLp (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) = ψ.ofLp y
        exact congrArg ψ.ofLp (by ext z; cases z <;> rfl)
      right_inv := fun ψ ↦ by
        ext y
        have hslice : twoBlockSliceRight (y ∘ Sum.inl)
            (WithLp.toLp 2 (fun z : ι ⊕ ι → ZMod 2 ↦
              (tensorOneLocal (fun j ↦ if z (Sum.inl (π.symm j)) = 0 then gateI1 else U.symm)
                (twoBlockSliceRight (z ∘ Sum.inl) ψ)).ofLp (z ∘ Sum.inr))) =
            tensorOneLocal (fun j ↦ if y (Sum.inl (π.symm j)) = 0 then gateI1 else U.symm)
              (twoBlockSliceRight (y ∘ Sum.inl) ψ) := by
          ext x₂; rfl
        change (tensorOneLocal _ _).ofLp (y ∘ Sum.inr) = ψ.ofLp y
        rw [hslice, ← compUnitary_apply, ← tensorOneLocal_comp]
        have hid : (fun j : ι ↦ compUnitary
            (if y (Sum.inl (π.symm j)) = 0 then gateI1 else U)
            (if y (Sum.inl (π.symm j)) = 0 then gateI1 else U.symm)) =
            fun _ ↦ LinearIsometryEquiv.refl ℂ _ := by
          ext j ψ₀ x₀
          by_cases h0 : y (Sum.inl (π.symm j)) = 0
          · simp [h0, gateI1_eq]
          · simp [h0]
        rw [hid, tensorOneLocal_refl]
        change ψ.ofLp (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) = ψ.ofLp y
        exact congrArg ψ.ofLp (by ext z; cases z <;> rfl) }
  norm_map' := fun ψ ↦ by
    let e : ((ι → ZMod 2) × (ι → ZMod 2)) ≃ (ι ⊕ ι → ZMod 2) :=
      { toFun := fun p ↦ Sum.elim p.1 p.2
        invFun := fun y ↦ (y ∘ Sum.inl, y ∘ Sum.inr)
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by ext z; cases z <;> rfl }
    set res : QuditSpace (ZMod 2) (ι ⊕ ι) := WithLp.toLp 2 (fun y : ι ⊕ ι → ZMod 2 ↦
      (tensorOneLocal (fun j ↦ if y (Sum.inl (π.symm j)) = 0 then gateI1 else U)
        (twoBlockSliceRight (y ∘ Sum.inl) ψ)).ofLp (y ∘ Sum.inr))
    change ‖res‖ = ‖ψ‖
    have hsq : ‖res‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      have hL : ∑ x₂ : ι → ZMod 2, ‖res.ofLp (e (x₁, x₂))‖ ^ 2 =
          ‖tensorOneLocal (fun j ↦ if x₁ (π.symm j) = 0 then gateI1 else U)
            (twoBlockSliceRight x₁ ψ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      have hR : ∑ x₂ : ι → ZMod 2, ‖ψ.ofLp (e (x₁, x₂))‖ ^ 2 =
          ‖twoBlockSliceRight x₁ ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [hL, hR, (tensorOneLocal _).norm_map]
    nlinarith [norm_nonneg res, norm_nonneg ψ]

theorem globalCU_apply (U : UnitaryOp (ZMod 2) (Fin 1)) (π : Equiv.Perm ι)
    (ψ : QuditSpace (ZMod 2) (ι ⊕ ι)) (y : ι ⊕ ι → ZMod 2) :
    (globalCU U π ψ).ofLp y =
      (tensorOneLocal (fun j ↦ if y (Sum.inl (π.symm j)) = 0 then gateI1 else U)
        (twoBlockSliceRight (y ∘ Sum.inl) ψ)).ofLp (y ∘ Sum.inr) := by rfl

/-- Conjugation identity underlying Lemma `lem:cu-perm-invariant`: permuting block 1 by `π₁` and
block 2 by `π₂` conjugates `globalCU U π` to `globalCU U (π₂ * π * π₁⁻¹)`. -/
theorem conjUnitary_perm_globalCU (U : UnitaryOp (ZMod 2) (Fin 1)) (π π₁ π₂ : Equiv.Perm ι) :
    conjUnitary (permUnitary (ZMod 2) (Equiv.Perm.sumCongr π₁ π₂)) (globalCU U π) =
      globalCU U (π₂ * π * π₁⁻¹) := by
  ext ψ y
  rw [conjUnitary_apply, permUnitary_apply, globalCU_apply, globalCU_apply]
  rw [tensorOneLocal_apply, tensorOneLocal_apply]
  have hcomp : ∀ (x : ι → ZMod 2),
      (twoBlockSliceRight ((y ∘ Equiv.Perm.sumCongr π₁ π₂) ∘ Sum.inl)
        ((permUnitary (ZMod 2) (Equiv.Perm.sumCongr π₁ π₂)).symm ψ)).ofLp x =
      (twoBlockSliceRight (y ∘ Sum.inl) ψ).ofLp (x ∘ π₂.symm) := by
    intro x
    rw [permUnitary_symm]
    change ((permUnitary (ZMod 2) (Equiv.Perm.sumCongr π₁ π₂)⁻¹) ψ).ofLp
      (Sum.elim (y ∘ Sum.inl ∘ π₁) x) = ψ.ofLp (Sum.elim (y ∘ Sum.inl) (x ∘ π₂.symm))
    rw [permUnitary_apply]
    refine congrArg ψ.ofLp ?_
    ext z; cases z with
    | inl i => simp
    | inr i => rfl
  simp_rw [hcomp]
  let e : (ι → ZMod 2) ≃ (ι → ZMod 2) := Equiv.arrowCongr π₂.symm (Equiv.refl (ZMod 2))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he_inv : e x ∘ π₂.symm = x := by
    ext i; change x (π₂ (π₂.symm i)) = x i; simp
  rw [he_inv]
  congr 1
  rw [← Equiv.prod_comp π₂.symm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hctrl : (y ∘ Equiv.Perm.sumCongr π₁ π₂) (Sum.inl (π.symm (π₂.symm j))) =
      y (Sum.inl ((π₂ * π * π₁⁻¹).symm j)) := by
    have hinv : (π₂ * π * π₁⁻¹)⁻¹ = π₁ * π⁻¹ * π₂⁻¹ := by simp [mul_assoc]
    change y (Sum.inl (π₁ (π.symm (π₂.symm j)))) = y (Sum.inl ((π₂ * π * π₁⁻¹)⁻¹ j))
    rw [hinv]; rfl
  have hxt : e x (π₂.symm j) = x j := by
    change x (π₂ (π₂.symm j)) = x j; simp
  have hyt : ((y ∘ Equiv.Perm.sumCongr π₁ π₂) ∘ Sum.inr) (π₂.symm j) = y (Sum.inr j) := by
    change y (Sum.inr (π₂ (π₂.symm j))) = y (Sum.inr j); simp
  rw [hctrl, hxt, hyt]; rfl

/-- **Global depth-one `CNOT(π)` circuit over an arbitrary finite field `F`** (`main.tex:982`):
maps computational basis state `|x₁, x₂⟩ ↦ |x₁, x₂ + x₁ ∘ π⁻¹⟩` (adding control qudit `i` in
block 1 to target qudit `π i` in block 2). -/
noncomputable def globalCNOT (F : Type*) [Field F] [Fintype F] (π : Equiv.Perm ι) :
    UnitaryOp F (ι ⊕ ι) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun y : ι ⊕ ι → F ↦
        ψ.ofLp (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j)))))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun y : ι ⊕ ι → F ↦
        ψ.ofLp (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) + y (Sum.inl (π.symm j)))))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ψ ↦ by
        ext y; refine congrArg ψ.ofLp ?_
        ext z; cases z with
        | inl i => rfl
        | inr j => simp
      right_inv := fun ψ ↦ by
        ext y; refine congrArg ψ.ofLp ?_
        ext z; cases z with
        | inl i => rfl
        | inr j => simp }
  norm_map' := fun ψ ↦ by
    let e : (ι ⊕ ι → F) ≃ (ι ⊕ ι → F) :=
      { toFun := fun y ↦ Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j)))
        invFun := fun y ↦ Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) + y (Sum.inl (π.symm j)))
        left_inv := fun y ↦ by ext z; cases z <;> simp
        right_inv := fun y ↦ by ext z; cases z <;> simp }
    change ‖WithLp.toLp 2 (fun y ↦ ψ.ofLp (e y))‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun y ↦ ψ.ofLp (e y))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun y ↦ ψ.ofLp (e y))), norm_nonneg ψ]

theorem globalCNOT_apply {F : Type*} [Field F] [Fintype F] (π : Equiv.Perm ι)
    (ψ : QuditSpace F (ι ⊕ ι)) (y : ι ⊕ ι → F) :
    (globalCNOT F π ψ).ofLp y =
      ψ.ofLp (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j)))) := by rfl

theorem globalCNOT_symm_apply {F : Type*} [Field F] [Fintype F] (π : Equiv.Perm ι)
    (ψ : QuditSpace F (ι ⊕ ι)) (y : ι ⊕ ι → F) :
    ((globalCNOT F π).symm ψ).ofLp y =
      ψ.ofLp (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) + y (Sum.inl (π.symm j)))) := by rfl

theorem conjUnitary_perm_globalCNOT {F : Type*} [Field F] [Fintype F] (π π₁ π₂ : Equiv.Perm ι) :
    conjUnitary (permUnitary F (Equiv.Perm.sumCongr π₁ π₂)) (globalCNOT F π) =
      globalCNOT F (π₂ * π * π₁⁻¹) := by
  ext ψ y
  rw [conjUnitary_apply, permUnitary_apply, globalCNOT_apply, permUnitary_symm, permUnitary_apply,
    globalCNOT_apply]
  refine congrArg ψ.ofLp ?_
  ext z; cases z with
  | inl i => simp
  | inr j =>
    have hinv : (π₂ * π * π₁⁻¹)⁻¹ = π₁ * π⁻¹ * π₂⁻¹ := by simp [mul_assoc]
    change y (Sum.inr (π₂ (π₂.symm j))) - y (Sum.inl (π₁ (π.symm (π₂.symm j)))) =
      y (Sum.inr j) - y (Sum.inl ((π₂ * π * π₁⁻¹)⁻¹ j))
    rw [Equiv.apply_symm_apply, hinv]; rfl

/-- Over `ZMod 2`, `globalCNOT (ZMod 2) π` coincides with `globalCU gateX1 π`. -/
theorem globalCNOT_zmod2_eq_globalCU (π : Equiv.Perm ι) :
    globalCNOT (ZMod 2) π = globalCU gateX1 π := by
  ext ψ y
  rw [globalCNOT_apply, globalCU_apply, tensorOneLocal_apply]
  let x₀ : ι → ZMod 2 := fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j))
  rw [Finset.sum_eq_single x₀]
  · have hprod : ∏ j : ι,
        ((if y (Sum.inl (π.symm j)) = 0 then gateI1 else gateX1)
          (EuclideanSpace.single (fun _ ↦ x₀ j) 1)).ofLp (fun _ ↦ y (Sum.inr j)) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases h0 : y (Sum.inl (π.symm j)) = 0
      · simp only [h0, ↓reduceIte, gateI1_eq]
        have hx : x₀ j = y (Sum.inr j) := by simp [x₀, h0]
        change (EuclideanSpace.single (fun _ : Fin 1 ↦ x₀ j) (1 : ℂ)).ofLp
          (fun _ ↦ y (Sum.inr j)) = 1
        rw [hx]; simp [EuclideanSpace.single]
      · simp only [h0, ↓reduceIte, gateX1_eq, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
        have h1 : y (Sum.inl (π.symm j)) = 1 := by
          rcases zmod2_cases (y (Sum.inl (π.symm j))) with h | h
          · exact absurd h h0
          · exact h
        have hdot : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ⬝ᵥ (fun _ ↦ y (Sum.inr j)) = 0 := by
          simp [dotProduct]
        rw [hdot, AddChar.map_zero_eq_one, one_mul]
        have hsub : (fun _ : Fin 1 ↦ y (Sum.inr j)) - (fun _ ↦ 1) = fun _ ↦ x₀ j := by
          ext _; simp [x₀, h1]
        rw [hsub]; simp [EuclideanSpace.single]
    dsimp only [Function.comp_apply]
    rw [hprod, one_mul]; rfl
  · intro x _ hne
    have hex : ∃ j : ι, x j ≠ x₀ j := by by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨j, hj⟩ := hex
    have hz : ∏ i : ι,
        ((if y (Sum.inl (π.symm i)) = 0 then gateI1 else gateX1)
          (EuclideanSpace.single (fun _ ↦ x i) 1)).ofLp (fun _ ↦ y (Sum.inr i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases h0 : y (Sum.inl (π.symm j)) = 0
      · simp only [h0, ↓reduceIte, gateI1_eq]
        have hneq : (fun _ : Fin 1 ↦ y (Sum.inr j)) ≠ fun _ ↦ x j := by
          intro h; apply hj; simpa [x₀, h0] using (congrFun h 0).symm
        change (EuclideanSpace.single (fun _ : Fin 1 ↦ x j) (1 : ℂ)).ofLp
          (fun _ ↦ y (Sum.inr j)) = 0
        simp [EuclideanSpace.single, hneq]
      · simp only [h0, ↓reduceIte, gateX1_eq, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
        have h1 : y (Sum.inl (π.symm j)) = 1 := by
          rcases zmod2_cases (y (Sum.inl (π.symm j))) with h | h
          · exact absurd h h0
          · exact h
        have hneq : (fun _ : Fin 1 ↦ y (Sum.inr j)) - (fun _ ↦ 1) ≠ fun _ ↦ x j := by
          intro h; apply hj
          have := congrFun h 0
          simpa [x₀, h1] using this.symm
        simp [EuclideanSpace.single, hneq]
    dsimp only [Function.comp_apply]
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Global depth-one `CZ(π)` circuit over an arbitrary finite field `F`**
(`main.tex:982, 1061-1072`): diagonal unitary multiplying `|y₁, y₂⟩` by
`χ(∑ i, y₁ i * y₂ (π i))` where `χ = AddChar.FiniteField.primitiveChar_to_Complex F`. -/
noncomputable def globalCZ (F : Type*) [Field F] [Fintype F] (π : Equiv.Perm ι) :
    UnitaryOp F (ι ⊕ ι) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun y : ι ⊕ ι → F ↦
        AddChar.FiniteField.primitiveChar_to_Complex F
          (∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i))) * ψ.ofLp y)
      invFun := fun ψ ↦ WithLp.toLp 2 (fun y : ι ⊕ ι → F ↦
        AddChar.FiniteField.primitiveChar_to_Complex F
          (-(∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i)))) * ψ.ofLp y)
      map_add' := fun u v ↦ by ext y; simp [mul_add]
      map_smul' := fun c u ↦ by
        ext y; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun ψ ↦ by
        ext y
        let χ := AddChar.FiniteField.primitiveChar_to_Complex F
        change χ (-(∑ i, y (Sum.inl i) * y (Sum.inr (π i)))) *
          (χ (∑ i, y (Sum.inl i) * y (Sum.inr (π i))) * ψ.ofLp y) = ψ.ofLp y
        rw [← mul_assoc, ← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one, one_mul]
      right_inv := fun ψ ↦ by
        ext y
        let χ := AddChar.FiniteField.primitiveChar_to_Complex F
        change χ (∑ i, y (Sum.inl i) * y (Sum.inr (π i))) *
          (χ (-(∑ i, y (Sum.inl i) * y (Sum.inr (π i)))) * ψ.ofLp y) = ψ.ofLp y
        rw [← mul_assoc, ← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one, one_mul] }
  norm_map' := fun ψ ↦ by
    let χ := AddChar.FiniteField.primitiveChar_to_Complex F
    have hnorm1 : ∀ x : F, ‖χ x‖ = 1 := by
      intro x
      have hpow : (χ x) ^ Fintype.card F = 1 := by
        rw [← χ.map_nsmul_eq_pow]
        have hx : Fintype.card F • x = 0 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := x))
        rw [hx, χ.map_zero_eq_one]
      have hnp : ‖χ x‖ ^ Fintype.card F = 1 := by rw [← norm_pow, hpow, norm_one]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_pos.ne').mp
        (by rw [hnp, one_pow])
    set res : QuditSpace F (ι ⊕ ι) := WithLp.toLp 2 (fun y : ι ⊕ ι → F ↦
      χ (∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i))) * ψ.ofLp y)
    change ‖res‖ = ‖ψ‖
    have hsq : ‖res‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change ‖χ _ * ψ.ofLp y‖ ^ 2 = ‖ψ.ofLp y‖ ^ 2
      rw [norm_mul, hnorm1, one_mul]
    nlinarith [norm_nonneg res, norm_nonneg ψ]

theorem globalCZ_apply {F : Type*} [Field F] [Fintype F] (π : Equiv.Perm ι)
    (ψ : QuditSpace F (ι ⊕ ι)) (y : ι ⊕ ι → F) :
    (globalCZ F π ψ).ofLp y =
      AddChar.FiniteField.primitiveChar_to_Complex F
        (∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i))) * ψ.ofLp y := by rfl

theorem globalCZ_symm_apply {F : Type*} [Field F] [Fintype F] (π : Equiv.Perm ι)
    (ψ : QuditSpace F (ι ⊕ ι)) (y : ι ⊕ ι → F) :
    ((globalCZ F π).symm ψ).ofLp y =
      AddChar.FiniteField.primitiveChar_to_Complex F
        (-(∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i)))) * ψ.ofLp y := by rfl

theorem conjUnitary_perm_globalCZ {F : Type*} [Field F] [Fintype F] (π π₁ π₂ : Equiv.Perm ι) :
    conjUnitary (permUnitary F (Equiv.Perm.sumCongr π₁ π₂)) (globalCZ F π) =
      globalCZ F (π₂ * π * π₁⁻¹) := by
  ext ψ y
  rw [conjUnitary_apply, permUnitary_apply, globalCZ_apply, permUnitary_symm, permUnitary_apply,
    globalCZ_apply]
  have hsum :
      ∑ i : ι, (y ∘ Equiv.Perm.sumCongr π₁ π₂) (Sum.inl i) *
        (y ∘ Equiv.Perm.sumCongr π₁ π₂) (Sum.inr (π i)) =
      ∑ j : ι, y (Sum.inl j) * y (Sum.inr ((π₂ * π * π₁⁻¹) j)) := by
    rw [← Equiv.sum_comp π₁.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change y (Sum.inl (π₁ (π₁.symm j))) * y (Sum.inr (π₂ (π (π₁.symm j)))) =
      y (Sum.inl j) * y (Sum.inr ((π₂ * π * π₁⁻¹) j))
    simp [mul_assoc]
  have harg : (y ∘ Equiv.Perm.sumCongr π₁ π₂) ∘ (Equiv.Perm.sumCongr π₁ π₂).symm = y := by
    ext z; cases z <;> simp
  rw [hsum]
  exact congrArg (_ * ψ.ofLp ·) harg

/-- Over `ZMod 2`, `globalCZ (ZMod 2) π` coincides with `globalCU gateZ1 π`. -/
theorem globalCZ_zmod2_eq_globalCU (π : Equiv.Perm ι) :
    globalCZ (ZMod 2) π = globalCU gateZ1 π := by
  ext ψ y
  rw [globalCZ_apply, globalCU_apply, tensorOneLocal_apply]
  rw [Finset.sum_eq_single (y ∘ Sum.inr)]
  · have hprod : ∏ j : ι,
        ((if y (Sum.inl (π.symm j)) = 0 then gateI1 else gateZ1)
          (EuclideanSpace.single (fun _ ↦ y (Sum.inr j)) 1)).ofLp (fun _ ↦ y (Sum.inr j)) =
      AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
        (∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i))) := by
      let χ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
      have hχ_sum : ∀ (s : Finset ι) (f : ι → ZMod 2),
          χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [χ.map_zero_eq_one]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, χ.map_add_eq_mul, ih]
      change ∏ j : ι, _ = χ (∑ i : ι, y (Sum.inl i) * y (Sum.inr (π i)))
      rw [hχ_sum]
      rw [← Equiv.prod_comp π]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      by_cases h0 : y (Sum.inl i) = 0
      · simp only [h0, ↓reduceIte, gateI1_eq, zero_mul, χ.map_zero_eq_one]
        change (EuclideanSpace.single (fun _ : Fin 1 ↦ y (Sum.inr (π i))) (1 : ℂ)).ofLp
          (fun _ ↦ y (Sum.inr (π i))) = 1
        simp [EuclideanSpace.single]
      · simp only [h0, ↓reduceIte, gateZ1_eq, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
        have h1 : y (Sum.inl i) = 1 := by
          rcases zmod2_cases (y (Sum.inl i)) with h | h
          · exact absurd h h0
          · exact h
        have hsub0 : (fun _ : Fin 1 ↦ y (Sum.inr (π i))) - (fun _ ↦ 0) =
            fun _ ↦ y (Sum.inr (π i)) := by ext _; simp
        rw [h1, one_mul, hsub0]
        have hdot : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ⬝ᵥ (fun _ ↦ y (Sum.inr (π i))) =
            y (Sum.inr (π i)) := by simp [dotProduct]
        rw [hdot]
        change χ (y (Sum.inr (π i))) *
          (EuclideanSpace.single (fun _ : Fin 1 ↦ y (Sum.inr (π i))) (1 : ℂ)).ofLp
            (fun _ ↦ y (Sum.inr (π i))) = χ (y (Sum.inr (π i)))
        simp [EuclideanSpace.single]
    dsimp only [Function.comp_apply]
    rw [hprod]
    change _ * ψ.ofLp y = _ * ψ.ofLp (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr))
    congr 1; exact congrArg ψ.ofLp (by ext z; cases z <;> rfl)
  · intro x _ hne
    have hex : ∃ j : ι, x j ≠ y (Sum.inr j) := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨j, hj⟩ := hex
    have hz : ∏ i : ι,
        ((if y (Sum.inl (π.symm i)) = 0 then gateI1 else gateZ1)
          (EuclideanSpace.single (fun _ ↦ x i) 1)).ofLp (fun _ ↦ y (Sum.inr i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hneq : (fun _ : Fin 1 ↦ y (Sum.inr j)) ≠ fun _ ↦ x j :=
        fun h ↦ hj (congrFun h 0).symm
      by_cases h0 : y (Sum.inl (π.symm j)) = 0
      · simp only [h0, ↓reduceIte, gateI1_eq]
        change (EuclideanSpace.single (fun _ : Fin 1 ↦ x j) (1 : ℂ)).ofLp
          (fun _ ↦ y (Sum.inr j)) = 0
        simp [EuclideanSpace.single, hneq]
      · simp only [h0, ↓reduceIte, gateZ1_eq, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
        have hsub0 : (fun _ : Fin 1 ↦ y (Sum.inr j)) - (fun _ ↦ 0) = fun _ ↦ y (Sum.inr j) := by
          ext _; simp
        rw [hsub0]
        simp [EuclideanSpace.single, hneq]
    dsimp only [Function.comp_apply]
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Section 5.3 Worked Example** (`main.tex:985-1007`):
For two 4-qubit blocks, the permutation `π = (1 4 2)(3)` in 1-indexed notation is
`0 ↦ 3, 1 ↦ 0, 2 ↦ 2, 3 ↦ 1` on `Fin 4`. -/
def exampleGlobalCNOTPerm : Equiv.Perm (Fin 4) where
  toFun := ![3, 0, 2, 1]
  invFun := ![1, 3, 2, 0]
  left_inv := by decide
  right_inv := by decide

theorem example_globalCNOT_four_qubits :
    exampleGlobalCNOTPerm 0 = 3 ∧
    exampleGlobalCNOTPerm 1 = 0 ∧
    exampleGlobalCNOTPerm 2 = 2 ∧
    exampleGlobalCNOTPerm 3 = 1 ∧
    globalCNOT (ZMod 2) exampleGlobalCNOTPerm = globalCU gateX1 exampleGlobalCNOTPerm :=
  ⟨rfl, rfl, rfl, rfl, globalCNOT_zmod2_eq_globalCU exampleGlobalCNOTPerm⟩

end GlobalCircuits

/-! ### 3. Lemma `lem:cu-perm-invariant` (`main.tex:1011-1020`) -/

section PermInvariant

variable {F mX₁ mZ₁ mX₂ mZ₂ ι : Type*}
  [Field F] [Fintype F] [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂]
  [Fintype ι] [DecidableEq ι]

/-- Abstract invariance of any global two-block operator `Φ` satisfying the conjugation law under
block-wise logical identity permutations. -/
theorem global_perm_invariant_of_conj
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (Φ : Equiv.Perm ι → UnitaryOp F (ι ⊕ ι))
    (hconj : ∀ π π₁ π₂ : Equiv.Perm ι,
      conjUnitary (permUnitary F (Equiv.Perm.sumCongr π₁ π₂)) (Φ π) = Φ (π₂ * π * π₁⁻¹))
    {π π₁ π₂ : Equiv.Perm ι}
    (hlog : IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (Φ π))
    (h₁ : IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary F π₁))
    (h₂ : IsUnitaryLogicalIdentity (cssCodespace Q₂) (permUnitary F π₂))
    (u : QuditSpace F (ι ⊕ ι)) (hu : u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂)) :
    Φ (π₂ * π * π₁) u = Φ π u := by
  have h₁_inv : IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary F π₁⁻¹) := by
    intro v hv
    have h := congrArg (permUnitary F π₁).symm (h₁ v hv)
    rw [LinearIsometryEquiv.symm_apply_apply, permUnitary_symm] at h
    exact h.symm
  have hid12 := permUnitary_sumCongr_logicalIdentity Q₁ Q₂ h₁_inv h₂
  have hid12_inv : IsUnitaryLogicalIdentity (cssCodespace (twoBlockCSSCode Q₁ Q₂))
      (permUnitary F (Equiv.Perm.sumCongr π₁⁻¹ π₂)).symm := by
    intro v hv
    have h := congrArg (permUnitary F (Equiv.Perm.sumCongr π₁⁻¹ π₂)).symm (hid12 v hv)
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm
  have heq : Φ (π₂ * π * π₁) =
      conjUnitary (permUnitary F (Equiv.Perm.sumCongr π₁⁻¹ π₂)) (Φ π) := by
    simpa using (hconj π π₁⁻¹ π₂).symm
  rw [heq, conjUnitary_apply, hid12_inv u hu, hid12 _ (hlog u hu)]

/-- **Lemma `lem:cu-perm-invariant`** (`main.tex:1011-1020`):
If both binary CSS codes `Q₁` and `Q₂` have distance `≥ 3`, and `π₁ ∈ Sym(H_{A₁}) ∪ Sym(H_{B₁})`
and `π₂ ∈ Sym(H_{A₂}) ∪ Sym(H_{B₂})` for parity-check matrices of `Q₁, Q₂`, then
`globalCU U (π₂ * π * π₁)` has the exact same logical action on
`cssCodespace (twoBlockCSSCode Q₁ Q₂)` as `globalCU U π`. -/
theorem globalCU_perm_invariant {r₁ s₁ r₂ s₂ : Type*}
    [Finite r₁] [Finite s₁] [Finite r₂] [Finite s₂]
    (Q₁ : CSSCode (ZMod 2) mX₁ mZ₁ ι) (Q₂ : CSSCode (ZMod 2) mX₂ mZ₂ ι)
    (hd₁ : 3 ≤ Q₁.minDistance) (hd₂ : 3 ≤ Q₂.minDistance)
    {H₁X : Matrix r₁ ι (ZMod 2)} (hH₁X : Q₁.xCode.IsParityCheckMatrix H₁X)
    {H₁Z : Matrix s₁ ι (ZMod 2)} (hH₁Z : Q₁.zCode.IsParityCheckMatrix H₁Z)
    {H₂X : Matrix r₂ ι (ZMod 2)} (hH₂X : Q₂.xCode.IsParityCheckMatrix H₂X)
    {H₂Z : Matrix s₂ ι (ZMod 2)} (hH₂Z : Q₂.zCode.IsParityCheckMatrix H₂Z)
    (U : UnitaryOp (ZMod 2) (Fin 1)) {π π₁ π₂ : Equiv.Perm ι}
    (hlog : IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (globalCU U π))
    (hπ₁ : π₁ ∈ colSymGroup H₁X ∨ π₁ ∈ colSymGroup H₁Z)
    (hπ₂ : π₂ ∈ colSymGroup H₂X ∨ π₂ ∈ colSymGroup H₂Z)
    (u : QuditSpace (ZMod 2) (ι ⊕ ι)) (hu : u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂)) :
    globalCU U (π₂ * π * π₁) u = globalCU U π u := by
  have := Fintype.ofFinite r₁
  have := Fintype.ofFinite s₁
  have := Fintype.ofFinite r₂
  have := Fintype.ofFinite s₂
  have hid₁ : IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary (ZMod 2) π₁) := by
    rcases hπ₁ with h | h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₁ hd₁ hH₁X h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₁ hd₁ hH₁Z h
  have hid₂ : IsUnitaryLogicalIdentity (cssCodespace Q₂) (permUnitary (ZMod 2) π₂) := by
    rcases hπ₂ with h | h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₂ hd₂ hH₂X h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₂ hd₂ hH₂Z h
  exact global_perm_invariant_of_conj Q₁ Q₂ (globalCU U) (conjUnitary_perm_globalCU U)
    hlog hid₁ hid₂ u hu

/-- Qudit version of Lemma `lem:cu-perm-invariant` for `globalCNOT F`. -/
theorem globalCNOT_perm_invariant [DecidableEq F] {r₁ s₁ r₂ s₂ : Type*}
    [Finite r₁] [Finite s₁] [Finite r₂] [Finite s₂]
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (hd₁ : 3 ≤ Q₁.minDistance) (hd₂ : 3 ≤ Q₂.minDistance)
    {H₁X : Matrix r₁ ι F} (hH₁X : Q₁.xCode.IsParityCheckMatrix H₁X)
    {H₁Z : Matrix s₁ ι F} (hH₁Z : Q₁.zCode.IsParityCheckMatrix H₁Z)
    {H₂X : Matrix r₂ ι F} (hH₂X : Q₂.xCode.IsParityCheckMatrix H₂X)
    {H₂Z : Matrix s₂ ι F} (hH₂Z : Q₂.zCode.IsParityCheckMatrix H₂Z)
    {π π₁ π₂ : Equiv.Perm ι}
    (hlog : IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (globalCNOT F π))
    (hπ₁ : π₁ ∈ colSymGroup H₁X ∨ π₁ ∈ colSymGroup H₁Z)
    (hπ₂ : π₂ ∈ colSymGroup H₂X ∨ π₂ ∈ colSymGroup H₂Z)
    (u : QuditSpace F (ι ⊕ ι)) (hu : u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂)) :
    globalCNOT F (π₂ * π * π₁) u = globalCNOT F π u := by
  have := Fintype.ofFinite r₁
  have := Fintype.ofFinite s₁
  have := Fintype.ofFinite r₂
  have := Fintype.ofFinite s₂
  have hid₁ : IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary F π₁) := by
    rcases hπ₁ with h | h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₁ hd₁ hH₁X h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₁ hd₁ hH₁Z h
  have hid₂ : IsUnitaryLogicalIdentity (cssCodespace Q₂) (permUnitary F π₂) := by
    rcases hπ₂ with h | h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₂ hd₂ hH₂X h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₂ hd₂ hH₂Z h
  exact global_perm_invariant_of_conj Q₁ Q₂ (globalCNOT F) conjUnitary_perm_globalCNOT
    hlog hid₁ hid₂ u hu

/-- Qudit version of Lemma `lem:cu-perm-invariant` for `globalCZ F`. -/
theorem globalCZ_perm_invariant [DecidableEq F] {r₁ s₁ r₂ s₂ : Type*}
    [Finite r₁] [Finite s₁] [Finite r₂] [Finite s₂]
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (hd₁ : 3 ≤ Q₁.minDistance) (hd₂ : 3 ≤ Q₂.minDistance)
    {H₁X : Matrix r₁ ι F} (hH₁X : Q₁.xCode.IsParityCheckMatrix H₁X)
    {H₁Z : Matrix s₁ ι F} (hH₁Z : Q₁.zCode.IsParityCheckMatrix H₁Z)
    {H₂X : Matrix r₂ ι F} (hH₂X : Q₂.xCode.IsParityCheckMatrix H₂X)
    {H₂Z : Matrix s₂ ι F} (hH₂Z : Q₂.zCode.IsParityCheckMatrix H₂Z)
    {π π₁ π₂ : Equiv.Perm ι}
    (hlog : IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (globalCZ F π))
    (hπ₁ : π₁ ∈ colSymGroup H₁X ∨ π₁ ∈ colSymGroup H₁Z)
    (hπ₂ : π₂ ∈ colSymGroup H₂X ∨ π₂ ∈ colSymGroup H₂Z)
    (u : QuditSpace F (ι ⊕ ι)) (hu : u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂)) :
    globalCZ F (π₂ * π * π₁) u = globalCZ F π u := by
  have := Fintype.ofFinite r₁
  have := Fintype.ofFinite s₁
  have := Fintype.ofFinite r₂
  have := Fintype.ofFinite s₂
  have hid₁ : IsUnitaryLogicalIdentity (cssCodespace Q₁) (permUnitary F π₁) := by
    rcases hπ₁ with h | h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₁ hd₁ hH₁X h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₁ hd₁ hH₁Z h
  have hid₂ : IsUnitaryLogicalIdentity (cssCodespace Q₂) (permUnitary F π₂) := by
    rcases hπ₂ with h | h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q₂ hd₂ hH₂X h
    · exact permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q₂ hd₂ hH₂Z h
  exact global_perm_invariant_of_conj Q₁ Q₂ (globalCZ F) conjUnitary_perm_globalCZ
    hlog hid₁ hid₂ u hu

end PermInvariant

/-! ### 4. Stabilizer characterizations of `globalCNOT` and `globalCZ` (incl. qudit Remark) -/

section StabilizerCharacterization

variable {F mX₁ mZ₁ mX₂ mZ₂ ι : Type*}
  [Field F] [Fintype F] [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂]
  [Fintype ι] [DecidableEq ι]

theorem conjUnitary_globalCNOT_pauli (π : Equiv.Perm ι) (a₁ a₂ b₁ b₂ : ι → F) :
    conjUnitary (globalCNOT F π) (stdQuditPauliUnitary (Sum.elim a₁ a₂) (Sum.elim b₁ b₂)) =
      stdQuditPauliUnitary (Sum.elim a₁ (a₂ + a₁ ∘ π.symm)) (Sum.elim (b₁ - b₂ ∘ π) b₂) := by
  ext ψ y
  rw [conjUnitary_apply, globalCNOT_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply,
    globalCNOT_symm_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  have hdot : Sum.elim b₁ b₂ ⬝ᵥ
      Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j))) =
      Sum.elim (b₁ - b₂ ∘ π) b₂ ⬝ᵥ y := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hperm : ∑ j : ι, b₂ j * y (Sum.inl (π.symm j)) = ∑ i : ι, b₂ (π i) * y (Sum.inl i) := by
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hperm]; ring
  have harg :
      Sum.elim ((Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j))) -
        Sum.elim a₁ a₂) ∘ Sum.inl)
        (fun j ↦ (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j))) -
          Sum.elim a₁ a₂) (Sum.inr j) +
          (Sum.elim (y ∘ Sum.inl) (fun j ↦ y (Sum.inr j) - y (Sum.inl (π.symm j))) -
            Sum.elim a₁ a₂) (Sum.inl (π.symm j))) =
      y - Sum.elim a₁ (a₂ + a₁ ∘ π.symm) := by
    ext z; cases z with
    | inl i => simp
    | inr j =>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
      ring
  rw [hdot, harg]

/-- **Section 5.3 Stabilizer Characterization for `globalCNOT`** (`main.tex:1030-1033`):
Over any finite field `F`, `globalCNOT F π` preserves `cssCodespace (twoBlockCSSCode Q₁ Q₂)`
if and only if `a ∘ π.symm ∈ Q₂.xStabilizer` for all `a ∈ Q₁.xStabilizer` and
`b ∘ π ∈ Q₁.zStabilizer` for all `b ∈ Q₂.zStabilizer`. -/
theorem isLogicalOp_globalCNOT_iff (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (π : Equiv.Perm ι) :
    IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (globalCNOT F π) ↔
      (∀ a ∈ Q₁.xStabilizer, a ∘ π.symm ∈ Q₂.xStabilizer) ∧
      (∀ b ∈ Q₂.zStabilizer, b ∘ π ∈ Q₁.zStabilizer) := by
  constructor
  · intro hlog
    have hinv : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
        (globalCNOT F π).symm u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂) :=
      (isLogicalOp_symm_iff _ _).mpr hlog
    have hstab : ∀ a b : ι ⊕ ι → F,
        (∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂), stdQuditPauliUnitary a b u = u) →
        a ∈ (twoBlockCSSCode Q₁ Q₂).xStabilizer ∧ b ∈ (twoBlockCSSCode Q₁ Q₂).zStabilizer := by
      intro a b hfix
      have hsc : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
          stdQuditPauli a b u = (1 : ℂ) • u := fun u hu ↦ by simpa using hfix u hu
      have hmem := (stdQuditPauli_acts_as_scalar_on_codespace_iff (twoBlockCSSCode Q₁ Q₂) a b 1).mp
        hsc
      exact ⟨hmem.1, hmem.2.1⟩
    constructor
    · intro a ha
      have hfix : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
          stdQuditPauliUnitary (Sum.elim a (a ∘ π.symm)) 0 u = u := by
        intro u hu
        have hconj := conjUnitary_globalCNOT_pauli (F := F) π a 0 0 0
        have h00 : (Sum.elim (0 : ι → F) (0 : ι → F)) = 0 := by ext z; cases z <;> rfl
        have h01 : Sum.elim ((0 : ι → F) - (0 : ι → F) ∘ π) (0 : ι → F) = 0 := by
          ext z; cases z <;> simp
        have h02 : (0 : ι → F) + a ∘ π.symm = a ∘ π.symm := zero_add _
        rw [h00, h01, h02] at hconj
        rw [← hconj, conjUnitary_apply]
        have hstab_in : Sum.elim a (0 : ι → F) ∈ (twoBlockCSSCode Q₁ Q₂).xStabilizer :=
          (mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨ha, Submodule.zero_mem _⟩
        have hfix_in := ((mem_cssCodespace_iff_stabilized _ _).mp (hinv u hu)).1 _ hstab_in
        rw [stdQuditPauliUnitary_apply, hfix_in, LinearIsometryEquiv.apply_symm_apply]
      exact ((mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mp (hstab _ _ hfix).1).2
    · intro b hb
      have hfix : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
          stdQuditPauliUnitary 0 (Sum.elim (-b ∘ π) b) u = u := by
        intro u hu
        have hconj := conjUnitary_globalCNOT_pauli (F := F) π 0 0 0 b
        have h00 : Sum.elim (0 : ι → F) (0 : ι → F) = 0 := by ext z; cases z <;> rfl
        have h01 : Sum.elim (0 : ι → F) ((0 : ι → F) + (0 : ι → F) ∘ π.symm) = 0 := by
          ext z; cases z <;> simp
        have h02 : (0 : ι → F) - b ∘ π = -b ∘ π := by ext i; simp
        rw [h00, h01, h02] at hconj
        rw [← hconj, conjUnitary_apply]
        have hstab_in : Sum.elim (0 : ι → F) b ∈ (twoBlockCSSCode Q₁ Q₂).zStabilizer :=
          (mem_zStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨Submodule.zero_mem _, hb⟩
        have hfix_in := ((mem_cssCodespace_iff_stabilized _ _).mp (hinv u hu)).2 _ hstab_in
        rw [stdQuditPauliUnitary_apply, hfix_in, LinearIsometryEquiv.apply_symm_apply]
      have hres := ((mem_zStabilizer_twoBlock_iff Q₁ Q₂ _).mp (hstab _ _ hfix).2).1
      have hneg : -(-b ∘ π) = b ∘ π := by ext i; simp
      rw [← hneg]
      exact Q₁.zStabilizer.neg_mem hres
  · rintro ⟨hX, hZ⟩ u hu
    rw [mem_cssCodespace_iff_stabilized] at hu ⊢
    constructor
    · intro a ha
      rw [mem_xStabilizer_twoBlock_iff] at ha
      have ha_pre : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr - (a ∘ Sum.inl) ∘ π.symm) ∈
          (twoBlockCSSCode Q₁ Q₂).xStabilizer := by
        rw [mem_xStabilizer_twoBlock_iff]
        exact ⟨ha.1, Q₂.xStabilizer.sub_mem ha.2 (hX _ ha.1)⟩
      have hconj := conjUnitary_globalCNOT_pauli (F := F) π
        (a ∘ Sum.inl) (a ∘ Sum.inr - (a ∘ Sum.inl) ∘ π.symm) 0 0
      have h00 : Sum.elim (0 : ι → F) (0 : ι → F) = 0 := by ext z; cases z <;> rfl
      have h01 : Sum.elim ((0 : ι → F) - (0 : ι → F) ∘ π) (0 : ι → F) = 0 := by
        ext z; cases z <;> simp
      have ha_eq : Sum.elim (a ∘ Sum.inl)
          (a ∘ Sum.inr - (a ∘ Sum.inl) ∘ π.symm + (a ∘ Sum.inl) ∘ π.symm) = a := by
        ext z; cases z <;> simp
      rw [h00, h01, ha_eq] at hconj
      have hstep := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCNOT F π u)) hconj
      rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
        stdQuditPauliUnitary_apply] at hstep
      rw [← hstep, hu.1 _ ha_pre]
    · intro b hb
      rw [mem_zStabilizer_twoBlock_iff] at hb
      have hb_pre : Sum.elim (b ∘ Sum.inl + (b ∘ Sum.inr) ∘ π) (b ∘ Sum.inr) ∈
          (twoBlockCSSCode Q₁ Q₂).zStabilizer := by
        rw [mem_zStabilizer_twoBlock_iff]
        exact ⟨Q₁.zStabilizer.add_mem hb.1 (hZ _ hb.2), hb.2⟩
      have hconj := conjUnitary_globalCNOT_pauli (F := F) π
        0 0 (b ∘ Sum.inl + (b ∘ Sum.inr) ∘ π) (b ∘ Sum.inr)
      have h00 : Sum.elim (0 : ι → F) (0 : ι → F) = 0 := by ext z; cases z <;> rfl
      have h01 : Sum.elim (0 : ι → F) ((0 : ι → F) + (0 : ι → F) ∘ π.symm) = 0 := by
        ext z; cases z <;> simp
      have hb_eq : Sum.elim (b ∘ Sum.inl + (b ∘ Sum.inr) ∘ π - (b ∘ Sum.inr) ∘ π)
          (b ∘ Sum.inr) = b := by
        ext z; cases z <;> simp
      rw [h00, h01, hb_eq] at hconj
      have hstep := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCNOT F π u)) hconj
      rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
        stdQuditPauliUnitary_apply] at hstep
      rw [← hstep, hu.2 _ hb_pre]

/-- **Section 5.3 Remark (`main.tex:1061-1072`)**:
Exact Pauli conjugation rules for qudit `globalCZ F π` over any finite field `F`:
`CZ(π) (X^{a₁} ⊗ I) CZ(π)† = X^{a₁} ⊗ Z^{a₁ ∘ π⁻¹}` and
`CZ(π) (I ⊗ X^{a₂}) CZ(π)† = Z^{a₂ ∘ π} ⊗ X^{a₂}`. -/
theorem conjUnitary_globalCZ_pauli_left (π : Equiv.Perm ι) (a₁ : ι → F) :
    conjUnitary (globalCZ F π) (stdQuditPauliUnitary (Sum.elim a₁ 0) 0) =
      stdQuditPauliUnitary (Sum.elim a₁ 0) (Sum.elim 0 (a₁ ∘ π.symm)) := by
  ext ψ y
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  rw [conjUnitary_apply, globalCZ_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply,
    globalCZ_symm_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  have hdot0 : (0 : ι ⊕ ι → F) ⬝ᵥ y = 0 := by simp [dotProduct]
  rw [hdot0, χ.map_zero_eq_one, one_mul, ← mul_assoc, ← χ.map_add_eq_mul]
  congr 1; congr 1
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
    Pi.zero_apply, Function.comp_apply, sub_zero, zero_mul, Finset.sum_const_zero, zero_add,
    sub_mul, Finset.sum_sub_distrib, neg_sub]
  have hperm : ∑ i : ι, a₁ i * y (Sum.inr (π i)) = ∑ j : ι, a₁ (π.symm j) * y (Sum.inr j) := by
    symm
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [← hperm]; ring

theorem conjUnitary_globalCZ_pauli_right (π : Equiv.Perm ι) (a₂ : ι → F) :
    conjUnitary (globalCZ F π) (stdQuditPauliUnitary (Sum.elim 0 a₂) 0) =
      stdQuditPauliUnitary (Sum.elim 0 a₂) (Sum.elim (a₂ ∘ π) 0) := by
  ext ψ y
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  rw [conjUnitary_apply, globalCZ_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply,
    globalCZ_symm_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  have hdot0 : (0 : ι ⊕ ι → F) ⬝ᵥ y = 0 := by simp [dotProduct]
  rw [hdot0, χ.map_zero_eq_one, one_mul, ← mul_assoc, ← χ.map_add_eq_mul]
  congr 1; congr 1
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
    Pi.zero_apply, Function.comp_apply, sub_zero, zero_mul, Finset.sum_const_zero, add_zero,
    mul_sub, Finset.sum_sub_distrib, neg_sub]
  have hcomm : ∑ i : ι, y (Sum.inl i) * a₂ (π i) = ∑ i : ι, a₂ (π i) * y (Sum.inl i) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hcomm]; ring

theorem conjUnitary_globalCZ_pauli_z (π : Equiv.Perm ι) (b : ι ⊕ ι → F) :
    conjUnitary (globalCZ F π) (stdQuditPauliUnitary 0 b) = stdQuditPauliUnitary 0 b := by
  ext ψ y
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  rw [conjUnitary_apply, globalCZ_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply,
    sub_zero, globalCZ_symm_apply, stdQuditPauliUnitary_apply, stdQuditPauli_apply, sub_zero]
  calc χ (∑ i, y (Sum.inl i) * y (Sum.inr (π i))) *
        (χ (b ⬝ᵥ y) * (χ (-(∑ i, y (Sum.inl i) * y (Sum.inr (π i)))) * ψ.ofLp y))
      = (χ (∑ i, y (Sum.inl i) * y (Sum.inr (π i))) *
          χ (-(∑ i, y (Sum.inl i) * y (Sum.inr (π i))))) * (χ (b ⬝ᵥ y) * ψ.ofLp y) := by ring
    _ = χ (b ⬝ᵥ y) * ψ.ofLp y := by
        rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one, one_mul]

/-- **Section 5.3 Stabilizer Characterization for `globalCZ` (incl. qudit Remark)**
(`main.tex:1050-1055, 1061-1072`):
Over any finite field `F`, `globalCZ F π` preserves `cssCodespace (twoBlockCSSCode Q₁ Q₂)`
if and only if `a ∘ π.symm ∈ Q₂.zStabilizer` for all `a ∈ Q₁.xStabilizer` and
`a ∘ π ∈ Q₁.zStabilizer` for all `a ∈ Q₂.xStabilizer`. -/
theorem isLogicalOp_globalCZ_iff (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι)
    (π : Equiv.Perm ι) :
    IsLogicalOp (cssCodespace (twoBlockCSSCode Q₁ Q₂)) (globalCZ F π) ↔
      (∀ a ∈ Q₁.xStabilizer, a ∘ π.symm ∈ Q₂.zStabilizer) ∧
      (∀ a ∈ Q₂.xStabilizer, a ∘ π ∈ Q₁.zStabilizer) := by
  constructor
  · intro hlog
    have hinv : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
        (globalCZ F π).symm u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂) :=
      (isLogicalOp_symm_iff _ _).mpr hlog
    constructor
    · intro a ha
      have hsc : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
          stdQuditPauli (Sum.elim a 0) (Sum.elim 0 (a ∘ π.symm)) u = (1 : ℂ) • u := by
        intro u hu
        rw [one_smul, ← stdQuditPauliUnitary_apply, ← conjUnitary_globalCZ_pauli_left π a,
          conjUnitary_apply, stdQuditPauliUnitary_apply]
        have hstab : Sum.elim a (0 : ι → F) ∈ (twoBlockCSSCode Q₁ Q₂).xStabilizer :=
          (mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨ha, Submodule.zero_mem _⟩
        rw [((mem_cssCodespace_iff_stabilized _ _).mp (hinv u hu)).1 _ hstab,
          LinearIsometryEquiv.apply_symm_apply]
      have hmem := ((stdQuditPauli_acts_as_scalar_on_codespace_iff _ _ _ 1).mp hsc).2.1
      exact ((mem_zStabilizer_twoBlock_iff Q₁ Q₂ _).mp hmem).2
    · intro a ha
      have hsc : ∀ u ∈ cssCodespace (twoBlockCSSCode Q₁ Q₂),
          stdQuditPauli (Sum.elim 0 a) (Sum.elim (a ∘ π) 0) u = (1 : ℂ) • u := by
        intro u hu
        rw [one_smul, ← stdQuditPauliUnitary_apply, ← conjUnitary_globalCZ_pauli_right π a,
          conjUnitary_apply, stdQuditPauliUnitary_apply]
        have hstab : Sum.elim (0 : ι → F) a ∈ (twoBlockCSSCode Q₁ Q₂).xStabilizer :=
          (mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨Submodule.zero_mem _, ha⟩
        rw [((mem_cssCodespace_iff_stabilized _ _).mp (hinv u hu)).1 _ hstab,
          LinearIsometryEquiv.apply_symm_apply]
      have hmem := ((stdQuditPauli_acts_as_scalar_on_codespace_iff _ _ _ 1).mp hsc).2.1
      exact ((mem_zStabilizer_twoBlock_iff Q₁ Q₂ _).mp hmem).1
  · rintro ⟨h12, h21⟩ u hu
    rw [mem_cssCodespace_iff_stabilized] at hu ⊢
    constructor
    · intro a ha
      rw [mem_xStabilizer_twoBlock_iff] at ha
      have hsplit : ∀ v : QuditSpace F (ι ⊕ ι),
          stdQuditPauli a 0 v =
            stdQuditPauli (Sum.elim (a ∘ Sum.inl) 0) 0
              (stdQuditPauli (Sum.elim 0 (a ∘ Sum.inr)) 0 v) := by
        intro v; ext y
        simp only [stdQuditPauli_apply, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
        refine congrArg v.ofLp ?_
        ext z; cases z <;> simp
      rw [hsplit]
      have hright : stdQuditPauli (Sum.elim 0 (a ∘ Sum.inr)) 0 (globalCZ F π u) =
          globalCZ F π u := by
        have hconj := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCZ F π u))
          (conjUnitary_globalCZ_pauli_right (F := F) π (a ∘ Sum.inr))
        rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
          stdQuditPauliUnitary_apply] at hconj
        have hu2 : stdQuditPauli (Sum.elim (0 : ι → F) (a ∘ Sum.inr)) 0 u = u :=
          hu.1 _ ((mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨Submodule.zero_mem _, ha.2⟩)
        rw [hu2] at hconj
        have hz_comm : stdQuditPauli 0 (Sum.elim ((a ∘ Sum.inr) ∘ π) 0) (globalCZ F π u) =
            globalCZ F π u := by
          have hz_c := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCZ F π u))
            (conjUnitary_globalCZ_pauli_z (F := F) π (Sum.elim ((a ∘ Sum.inr) ∘ π) 0))
          rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
            stdQuditPauliUnitary_apply] at hz_c
          have huz : stdQuditPauli 0 (Sum.elim ((a ∘ Sum.inr) ∘ π) 0) u = u :=
            hu.2 _ ((mem_zStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨h21 _ ha.2, Submodule.zero_mem _⟩)
          rw [← hz_c, huz]
        have hfac : stdQuditPauli (Sum.elim 0 (a ∘ Sum.inr)) (Sum.elim ((a ∘ Sum.inr) ∘ π) 0)
            (globalCZ F π u) =
            stdQuditPauli (Sum.elim 0 (a ∘ Sum.inr)) 0
              (stdQuditPauli 0 (Sum.elim ((a ∘ Sum.inr) ∘ π) 0) (globalCZ F π u)) := by
          ext y
          simp only [stdQuditPauli_apply, sub_zero, zero_dotProduct, AddChar.map_zero_eq_one,
            one_mul]
          congr 1; congr 1
          simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
            Pi.zero_apply, sub_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [hfac, hz_comm] at hconj
        exact hconj.symm
      rw [hright]
      have hconj := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCZ F π u))
        (conjUnitary_globalCZ_pauli_left (F := F) π (a ∘ Sum.inl))
      rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
        stdQuditPauliUnitary_apply] at hconj
      have hu1 : stdQuditPauli (Sum.elim (a ∘ Sum.inl) 0) 0 u = u :=
        hu.1 _ ((mem_xStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨ha.1, Submodule.zero_mem _⟩)
      rw [hu1] at hconj
      have hz_comm : stdQuditPauli 0 (Sum.elim 0 ((a ∘ Sum.inl) ∘ π.symm)) (globalCZ F π u) =
          globalCZ F π u := by
        have hz_c := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCZ F π u))
          (conjUnitary_globalCZ_pauli_z (F := F) π (Sum.elim 0 ((a ∘ Sum.inl) ∘ π.symm)))
        rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
          stdQuditPauliUnitary_apply] at hz_c
        have huz : stdQuditPauli 0 (Sum.elim 0 ((a ∘ Sum.inl) ∘ π.symm)) u = u :=
          hu.2 _ ((mem_zStabilizer_twoBlock_iff Q₁ Q₂ _).mpr ⟨Submodule.zero_mem _, h12 _ ha.1⟩)
        rw [← hz_c, huz]
      have hfac : stdQuditPauli (Sum.elim (a ∘ Sum.inl) 0) (Sum.elim 0 ((a ∘ Sum.inl) ∘ π.symm))
          (globalCZ F π u) =
          stdQuditPauli (Sum.elim (a ∘ Sum.inl) 0) 0
            (stdQuditPauli 0 (Sum.elim 0 ((a ∘ Sum.inl) ∘ π.symm)) (globalCZ F π u)) := by
        ext y
        simp only [stdQuditPauli_apply, sub_zero, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
        congr 1; congr 1
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
          Pi.zero_apply, sub_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hfac, hz_comm] at hconj
      exact hconj.symm
    · intro b hb
      have hz_c := congrArg (fun (U : UnitaryOp F (ι ⊕ ι)) ↦ U (globalCZ F π u))
        (conjUnitary_globalCZ_pauli_z (F := F) π b)
      rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply, stdQuditPauliUnitary_apply,
        stdQuditPauliUnitary_apply] at hz_c
      rw [← hz_c, hu.2 b hb]

end StabilizerCharacterization

end

end Papers.arxiv_2502_13889

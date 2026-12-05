module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.CyclicModule

/-!
# Embedding $\Theta : M_2 \to S = \mathbb{Z}_p[[X \times X]]$ (Proposition `\ref{KZprop}`)

This module constructs the canonical continuous $\mathbb{Z}_p$-linear homomorphism
$\Theta : M_2 = D_2/D_3 \to S = \mathbb{Z}_p[[X \times X]]$ of Proposition `\ref{KZprop}`
(`arXiv:2505.04816`, Subsection 3.1 `\label{Mnstruct}`) and proves the commutator formula
$\Theta([\widetilde{u}r_1, \widetilde{u}r_2]) = r_1(1) r_2(2) - r_2(1) r_1(2)$,
the $R$-equivariance $\Theta(b \cdot r) = \Theta(b)\widehat{r}$, and
$\mathrm{im}(\Theta) = S(1 - \gamma)$.

## Main declarations

* `Papers.arxiv_2505_04816.commBracket`: commutator pairing `(r₁, r₂) ↦ [w₁, w₂] mod D₃`.
* `Papers.arxiv_2505_04816.kzTheta`, `Papers.arxiv_2505_04816.kzTheta_commBracket`,
  `Papers.arxiv_2505_04816.kzTheta_smul`, `Papers.arxiv_2505_04816.continuous_kzTheta`,
  `Papers.arxiv_2505_04816.range_kzTheta`: Proposition `\ref{KZprop}`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Subsection 3.1 `\label{Mnstruct}`,
  lines 444–449 & 530–575): `commBracket`, `kzTheta`, `kzTheta_commBracket`, `kzTheta_smul`,
  `range_kzTheta`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

/-- Canonical `ℤ_[p]`-module structure on `M₂ = Additive (QuotientD2D3 p)`. -/
noncomputable instance instModulePadicInt_quotientD2D3 {p : ℕ} [Fact p.Prime] :
    Module ℤ_[p] (Additive (QuotientD2D3 p)) :=
  (isProP_quotientD2D3 p).module

section KZEmbedding

attribute [local instance] moduleQuotientD1D2 moduleQuotientD2D3

variable (p : ℕ) [Fact p.Prime]

private instance : T2Space (AbelianQuot p) :=
  Homeomorph.t2Space (abelianQuotTopEquiv p).symm.toHomeomorph

private instance : CompactSpace (AbelianQuot p) :=
  Homeomorph.compactSpace (abelianQuotTopEquiv p).symm.toHomeomorph

private instance : TotallyDisconnectedSpace (AbelianQuot p) :=
  Homeomorph.totallyDisconnectedSpace (abelianQuotTopEquiv p).symm.toHomeomorph

private lemma iwasawaAlgebraTwo_mul_comm (a b : IwasawaAlgebraTwo p) : a * b = b * a :=
  (iwasawaTwoMvPowerSeriesEquiv p).injective (by simp [mul_comm])

private lemma diagIwasawaTwo_mul_comm (a b : DiagIwasawaTwo p) : a * b = b * a :=
  (iwasawaTwoProdMvPowerSeriesEquiv p).injective (by simp [mul_comm])

private lemma isProP_multiplicative_diagIwasawaTwo :
    IsProP p (Multiplicative (DiagIwasawaTwo p)) := by
  have hcomp : CompactSpace (MvPowerSeries (Fin 4) ℤ_[p]) :=
    inferInstanceAs (CompactSpace ((Fin 4 →₀ ℕ) → ℤ_[p]))
  have hsymm_cont : Continuous (iwasawaTwoProdMvPowerSeriesEquiv p).symm := by
    have heq : ⇑(iwasawaTwoProdMvPowerSeriesEquiv p).symm =
        ⇑(completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotProdTopEquiv p).symm) ∘
          ⇑(mvEvalCoord p 4) := by
      funext x
      rw [iwasawaTwoProdMvPowerSeriesEquiv_def, AlgEquiv.symm_trans_apply,
        completedGroupAlgebra.domCongr_symm]
      rfl
    rw [heq]
    have hdom :
        Continuous (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotProdTopEquiv p).symm) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact completedGroupAlgebra.continuous_map ℤ_[p] _ _
    exact hdom.comp (MvPowerSeries.continuous_aeval (R := ℤ_[p]) (evalCoordHasEval p 4))
  let hHomeo : MvPowerSeries (Fin 4) ℤ_[p] ≃ₜ DiagIwasawaTwo p :=
    hsymm_cont.homeoOfEquivCompactToT2 (f := (iwasawaTwoProdMvPowerSeriesEquiv p).symm.toEquiv)
  let e : Multiplicative (MvPowerSeries (Fin 4) ℤ_[p]) ≃ₜ*
      Multiplicative (DiagIwasawaTwo p) :=
    { toFun := fun x ↦ ofAdd (hHomeo (toAdd x))
      invFun := fun y ↦ ofAdd (hHomeo.symm (toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by
        change ofAdd ((iwasawaTwoProdMvPowerSeriesEquiv p).symm (toAdd x + toAdd y)) =
          ofAdd ((iwasawaTwoProdMvPowerSeriesEquiv p).symm (toAdd x) +
            (iwasawaTwoProdMvPowerSeriesEquiv p).symm (toAdd y))
        rw [map_add]
      continuous_toFun := continuous_ofAdd.comp (hHomeo.continuous.comp continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (hHomeo.symm.continuous.comp continuous_toAdd) }
  exact (isProP_multiplicative_mvPowerSeries p 4).of_equiv e

/-- Commutator pairing `(r₁, r₂) ↦ [w₁, w₂] mod D₃` on `IwasawaAlgebraTwo p` into
`M₂ = Additive (QuotientD2D3 p)` (`main.tex` line 446). -/
noncomputable def commBracket (r₁ r₂ : IwasawaAlgebraTwo p) : Additive (QuotientD2D3 p) :=
  let w₁ : derivedSubgroup p :=
    Classical.choose (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₁).toMul))
  let w₂ : derivedSubgroup p :=
    Classical.choose (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₂).toMul))
  Additive.ofMul (QuotientGroup.mk
    ⟨commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p),
      Subgroup.le_topologicalClosure _ (commElem_mem_commutator w₁.2 w₂.2)⟩)

/-- `commBracket p r₁ r₂` is independent of the choice of lifts `w₁, w₂ ∈ D` of
`r₁ • uBar` and `r₂ • uBar`. -/
theorem commBracket_eq_of_mk {r₁ r₂ : IwasawaAlgebraTwo p} {w₁ w₂ : derivedSubgroup p}
    (hw₁ : Additive.ofMul (QuotientGroup.mk w₁) = freeCyclicActionEquiv p r₁)
    (hw₂ : Additive.ofMul (QuotientGroup.mk w₂) = freeCyclicActionEquiv p r₂) :
    commBracket p r₁ r₂ =
      Additive.ofMul (QuotientGroup.mk
        ⟨commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p),
          Subgroup.le_topologicalClosure _ (commElem_mem_commutator w₁.2 w₂.2)⟩) := by
  let u₁ : derivedSubgroup p :=
    Classical.choose (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₁).toMul))
  let u₂ : derivedSubgroup p :=
    Classical.choose (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₂).toMul))
  have hu₁ : QuotientGroup.mk u₁ = (freeCyclicActionEquiv p r₁).toMul :=
    Classical.choose_spec (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₁).toMul))
  have hu₂ : QuotientGroup.mk u₂ = (freeCyclicActionEquiv p r₂).toMul :=
    Classical.choose_spec (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₂).toMul))
  have hdiff₁ : (u₁ : freeProPTwo p)⁻¹ * (w₁ : freeProPTwo p) ∈ secondDerivedSubgroup p :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (hu₁.trans (congrArg Additive.toMul hw₁).symm))
  have hdiff₂ : (u₂ : freeProPTwo p)⁻¹ * (w₂ : freeProPTwo p) ∈ secondDerivedSubgroup p :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (hu₂.trans (congrArg Additive.toMul hw₂).symm))
  apply Additive.toMul.injective
  change (QuotientGroup.mk ⟨commElem (u₁ : freeProPTwo p) (u₂ : freeProPTwo p), _⟩ :
      QuotientD2D3 p) =
    QuotientGroup.mk ⟨commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p), _⟩
  apply QuotientGroup.eq.mpr
  change (commElem (u₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
    commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p) ∈ thirdDerivedSubgroup p
  let N₃ := thirdDerivedSubgroup p
  let _ : N₃.Normal := instNormal_thirdDerivedSubgroup p
  let c₁ : freeProPTwo p := (u₁ : freeProPTwo p)⁻¹ * (w₁ : freeProPTwo p)
  let c₂ : freeProPTwo p := (u₂ : freeProPTwo p)⁻¹ * (w₂ : freeProPTwo p)
  have hw₁_eq : (w₁ : freeProPTwo p) = (u₁ : freeProPTwo p) * c₁ := by simp [c₁]
  have hw₂_eq : (w₂ : freeProPTwo p) = (u₂ : freeProPTwo p) * c₂ := by simp [c₂]
  have h1 : (commElem (u₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
      commElem (w₁ : freeProPTwo p) (u₂ : freeProPTwo p) ∈ N₃ := by
    rw [hw₁_eq]
    have hid : (commElem (u₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
        commElem ((u₁ : freeProPTwo p) * c₁) (u₂ : freeProPTwo p) =
        (u₂ : freeProPTwo p)⁻¹ *
          commElem ((u₁ : freeProPTwo p)⁻¹ * (u₂ : freeProPTwo p)⁻¹ * (u₁ : freeProPTwo p)) c₁ *
          (u₂ : freeProPTwo p) := by
      simp only [commElem_def]; group
    rw [hid]
    have hconj : (u₁ : freeProPTwo p)⁻¹ * (u₂ : freeProPTwo p)⁻¹ * (u₁ : freeProPTwo p) ∈
        derivedSubgroup p := by
      simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem _
        ((derivedSubgroup p).inv_mem u₂.2) (u₁ : freeProPTwo p)⁻¹
    rw [← commElem_inv_eq c₁
      ((u₁ : freeProPTwo p)⁻¹ * (u₂ : freeProPTwo p)⁻¹ * (u₁ : freeProPTwo p))]
    simpa [mul_assoc] using ‹N₃.Normal›.conj_mem _
      (N₃.inv_mem (Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (H := secondDerivedSubgroup p) (K := derivedSubgroup p)
          hdiff₁ hconj)))
      (u₂ : freeProPTwo p)⁻¹
  have h2 : (commElem (w₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
      commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p) ∈ N₃ := by
    rw [hw₂_eq]
    let d : freeProPTwo p :=
      (u₂ : freeProPTwo p)⁻¹ * (w₁ : freeProPTwo p)⁻¹ * (u₂ : freeProPTwo p)
    have hid : (commElem (w₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
        commElem (w₁ : freeProPTwo p) ((u₂ : freeProPTwo p) * c₂) =
        commElem d⁻¹ c₂ := by
      simp only [d, commElem_def]; group
    rw [hid]
    have hd_mem : d ∈ derivedSubgroup p := by
      simpa [d, mul_assoc] using (instNormal_derivedSubgroup p).conj_mem _
        ((derivedSubgroup p).inv_mem w₁.2) (u₂ : freeProPTwo p)⁻¹
    rw [← commElem_inv_eq c₂ d⁻¹]
    exact N₃.inv_mem
      (Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (H := secondDerivedSubgroup p) (K := derivedSubgroup p)
          hdiff₂ ((derivedSubgroup p).inv_mem hd_mem)))
  have hprod : ((commElem (u₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
      commElem (w₁ : freeProPTwo p) (u₂ : freeProPTwo p)) *
      ((commElem (w₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
        commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p)) =
      (commElem (u₁ : freeProPTwo p) (u₂ : freeProPTwo p))⁻¹ *
        commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p) := by group
  rw [← hprod]; exact N₃.mul_mem h1 h2

/-- Heisenberg-type class-2 nilpotent profinite group `R × S` with law
`(r₁, s₁) * (r₂, s₂) = (r₁ + r₂, s₁ + s₂ + r₁(1) * r₂(2))`. -/
@[ext]
private structure NilpKernel : Type where
  fst : IwasawaAlgebraTwo p
  snd : DiagIwasawaTwo p

private noncomputable instance : Group (NilpKernel p) where
  mul x y := ⟨x.1 + y.1, x.2 + y.2 + leftEmbed p x.1 * rightEmbed p y.1⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.1, -x.2 + leftEmbed p x.1 * rightEmbed p x.1⟩
  mul_assoc x y z := by
    refine NilpKernel.ext (add_assoc _ _ _) ?_
    change (x.snd + y.snd + leftEmbed p x.fst * rightEmbed p y.fst) + z.snd +
        leftEmbed p (x.fst + y.fst) * rightEmbed p z.fst =
      x.snd + (y.snd + z.snd + leftEmbed p y.fst * rightEmbed p z.fst) +
        leftEmbed p x.fst * rightEmbed p (y.fst + z.fst)
    simp only [map_add, add_mul, mul_add]
    abel
  one_mul x := by
    refine NilpKernel.ext (zero_add _) ?_
    change 0 + x.snd + leftEmbed p 0 * rightEmbed p x.fst = x.snd
    simp
  mul_one x := by
    refine NilpKernel.ext (add_zero _) ?_
    change x.snd + 0 + leftEmbed p x.fst * rightEmbed p 0 = x.snd
    simp
  inv_mul_cancel x := by
    refine NilpKernel.ext (neg_add_cancel _) ?_
    change (-x.snd + leftEmbed p x.fst * rightEmbed p x.fst) + x.snd +
      leftEmbed p (-x.fst) * rightEmbed p x.fst = 0
    simp only [map_neg, neg_mul]
    abel

@[simp] private theorem nilpKernel_one_fst : (1 : NilpKernel p).fst = 0 := rfl
@[simp] private theorem nilpKernel_one_snd : (1 : NilpKernel p).snd = 0 := rfl
@[simp] private theorem nilpKernel_mul_fst (x y : NilpKernel p) : (x * y).fst = x.fst + y.fst := rfl
@[simp] private theorem nilpKernel_mul_snd (x y : NilpKernel p) :
    (x * y).snd = x.snd + y.snd + leftEmbed p x.fst * rightEmbed p y.fst := rfl
@[simp] private theorem nilpKernel_inv_fst (x : NilpKernel p) : x⁻¹.fst = -x.fst := rfl
@[simp] private theorem nilpKernel_inv_snd (x : NilpKernel p) :
    x⁻¹.snd = -x.snd + leftEmbed p x.fst * rightEmbed p x.fst := rfl

private noncomputable instance : TopologicalSpace (NilpKernel p) :=
  TopologicalSpace.induced (fun x : NilpKernel p ↦ (x.1, x.2)) inferInstance

private noncomputable def nilpKernelHomeomorph :
    NilpKernel p ≃ₜ IwasawaAlgebraTwo p × DiagIwasawaTwo p where
  toFun x := (x.1, x.2)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance : CompactSpace (NilpKernel p) :=
  (nilpKernelHomeomorph p).symm.compactSpace

private instance : TotallyDisconnectedSpace (NilpKernel p) :=
  Homeomorph.totallyDisconnectedSpace (nilpKernelHomeomorph p).symm

private theorem continuous_nilpKernelFst : Continuous (fun x : NilpKernel p ↦ x.1) :=
  (continuous_fst (X := IwasawaAlgebraTwo p) (Y := DiagIwasawaTwo p)).comp
    (nilpKernelHomeomorph p).continuous

private theorem continuous_nilpKernelSnd : Continuous (fun x : NilpKernel p ↦ x.2) :=
  (continuous_snd (X := IwasawaAlgebraTwo p) (Y := DiagIwasawaTwo p)).comp
    (nilpKernelHomeomorph p).continuous

private instance : IsTopologicalGroup (NilpKernel p) where
  continuous_mul := continuous_induced_rng.mpr (Continuous.prodMk
    (((continuous_nilpKernelFst p).comp continuous_fst).add
      ((continuous_nilpKernelFst p).comp continuous_snd))
    ((((continuous_nilpKernelSnd p).comp continuous_fst).add
      ((continuous_nilpKernelSnd p).comp continuous_snd)).add
      (((continuous_leftEmbed p).comp ((continuous_nilpKernelFst p).comp continuous_fst)).mul
        ((continuous_rightEmbed p).comp ((continuous_nilpKernelFst p).comp continuous_snd)))))
  continuous_inv := continuous_induced_rng.mpr (Continuous.prodMk
    (continuous_nilpKernelFst p).neg
    ((continuous_nilpKernelSnd p).neg.add
      (((continuous_leftEmbed p).comp (continuous_nilpKernelFst p)).mul
        ((continuous_rightEmbed p).comp (continuous_nilpKernelFst p)))))

private lemma isProP_nilpKernel : IsProP p (NilpKernel p) :=
  isProP_of_exact_proP p (isProP_multiplicative_diagIwasawaTwo p)
    (isProP_multiplicative_iwasawaAlgebraTwo p)
    { toFun := fun s ↦ ⟨0, toAdd s⟩
      map_one' := rfl
      map_mul' := fun s₁ s₂ ↦ by refine NilpKernel.ext ?_ ?_ <;> simp }
    (continuous_induced_rng.mpr (continuous_const.prodMk continuous_toAdd))
    { toFun := fun x ↦ ofAdd x.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
    (continuous_ofAdd.comp (continuous_nilpKernelFst p))
    (fun r ↦ ⟨⟨toAdd r, 0⟩, rfl⟩)
    (fun x ↦ by
      constructor
      · intro hx; exact ⟨ofAdd x.2, NilpKernel.ext hx.symm rfl⟩
      · rintro ⟨s, rfl⟩; rfl)

private noncomputable def nilpAct : AbelianQuot p →* MulAut (NilpKernel p) where
  toFun g :=
    { toFun := fun x ↦
        ⟨completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * x.1,
          diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) * x.2⟩
      invFun := fun x ↦
        ⟨completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g * x.1,
          diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) * x.2⟩
      left_inv := fun x ↦ by
        refine NilpKernel.ext ?_ ?_
        · change completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g *
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * x.fst) = x.fst
          rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
        · change diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) *
            (diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) * x.snd) = x.snd
          rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_mul]
      right_inv := fun x ↦ by
        refine NilpKernel.ext ?_ ?_
        · change completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ *
            (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g * x.fst) = x.fst
          rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
        · change diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) *
            (diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) * x.snd) = x.snd
          rw [← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul]
      map_mul' := fun x y ↦ by
        refine NilpKernel.ext ?_ ?_
        · change completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * (x.fst + y.fst) =
            completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * x.fst +
              completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * y.fst
          rw [mul_add]
        · change diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) *
              (x.snd + y.snd + leftEmbed p x.fst * rightEmbed p y.fst) =
            diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) * x.snd +
              diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) * y.snd +
              leftEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * x.fst) *
                rightEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * y.fst)
          simp only [map_mul, leftEmbed_of, rightEmbed_of, diagEmbed_of]
          have hterm :
              (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, 1) *
                leftEmbed p x.fst) *
              (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, g⁻¹) *
                rightEmbed p y.fst) =
              completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, g⁻¹) *
                (leftEmbed p x.fst * rightEmbed p y.fst) := by
            calc
              (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, 1) *
                  leftEmbed p x.fst) *
                (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, g⁻¹) *
                  rightEmbed p y.fst)
                = completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, 1) *
                    (leftEmbed p x.fst *
                      completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, g⁻¹)) *
                    rightEmbed p y.fst := by simp only [mul_assoc]
              _ = completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, 1) *
                    (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, g⁻¹) *
                      leftEmbed p x.fst) *
                    rightEmbed p y.fst := by
                  rw [diagIwasawaTwo_mul_comm p (leftEmbed p x.fst)]
              _ = (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, 1) *
                    completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (1, g⁻¹)) *
                    (leftEmbed p x.fst * rightEmbed p y.fst) := by simp only [mul_assoc]
              _ = completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g⁻¹, g⁻¹) *
                    (leftEmbed p x.fst * rightEmbed p y.fst) := by
                  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
          rw [mul_add, mul_add, hterm] }
  map_one' := MulEquiv.ext fun x ↦ by refine NilpKernel.ext ?_ ?_ <;> simp
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by
    refine NilpKernel.ext ?_ ?_
    · change completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (g₁ * g₂)⁻¹ * x.fst =
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁⁻¹ *
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂⁻¹ * x.fst)
      rw [mul_inv_rev, map_mul, ← mul_assoc,
        iwasawaAlgebraTwo_mul_comm p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂⁻¹)]
    · change diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (g₁ * g₂)⁻¹) * x.snd =
        diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁⁻¹) *
          (diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂⁻¹) * x.snd)
      rw [mul_inv_rev, map_mul, map_mul, ← mul_assoc,
        diagIwasawaTwo_mul_comm p
          (diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂⁻¹))]

@[simp]
private theorem nilpAct_apply (g : AbelianQuot p) (x : NilpKernel p) :
    nilpAct p g x =
      ⟨completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * x.1,
        diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹) * x.2⟩ := rfl

@[simp]
private theorem nilpAct_symm_apply (g : AbelianQuot p) (x : NilpKernel p) :
    (nilpAct p g).symm x =
      ⟨completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g * x.1,
        diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) * x.2⟩ := rfl

private abbrev MagnusSemidirectTwo : Type :=
  SemidirectProduct (NilpKernel p) (AbelianQuot p) (nilpAct p)

private noncomputable instance : TopologicalSpace (MagnusSemidirectTwo p) :=
  TopologicalSpace.induced (fun x : MagnusSemidirectTwo p ↦ (x.left, x.right)) inferInstance

private noncomputable def magnusTwoHomeomorph :
    MagnusSemidirectTwo p ≃ₜ NilpKernel p × AbelianQuot p where
  toFun x := (x.left, x.right)
  invFun q := SemidirectProduct.mk q.1 q.2
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance : CompactSpace (MagnusSemidirectTwo p) :=
  (magnusTwoHomeomorph p).symm.compactSpace

private instance : TotallyDisconnectedSpace (MagnusSemidirectTwo p) :=
  Homeomorph.totallyDisconnectedSpace (magnusTwoHomeomorph p).symm

private theorem continuous_magnusTwoLeft :
    Continuous (fun x : MagnusSemidirectTwo p ↦ x.left) :=
  (continuous_fst (X := NilpKernel p) (Y := AbelianQuot p)).comp (magnusTwoHomeomorph p).continuous

private theorem continuous_magnusTwoRight :
    Continuous (fun x : MagnusSemidirectTwo p ↦ x.right) :=
  (continuous_snd (X := NilpKernel p) (Y := AbelianQuot p)).comp (magnusTwoHomeomorph p).continuous

private instance : IsTopologicalGroup (MagnusSemidirectTwo p) where
  continuous_mul := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
      · change Continuous fun q : MagnusSemidirectTwo p × MagnusSemidirectTwo p ↦
          q.1.left.1 + completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) q.1.right⁻¹ * q.2.left.1
        refine ((continuous_nilpKernelFst p).comp
          ((continuous_magnusTwoLeft p).comp continuous_fst)).add ?_
        exact ((completedGroupAlgebra.continuous_of ℤ_[p] (AbelianQuot p)).comp
          ((continuous_magnusTwoRight p).comp continuous_fst).inv).mul
          ((continuous_nilpKernelFst p).comp ((continuous_magnusTwoLeft p).comp continuous_snd))
      · change Continuous fun q : MagnusSemidirectTwo p × MagnusSemidirectTwo p ↦
          q.1.left.2 +
            diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) q.1.right⁻¹) * q.2.left.2 +
            leftEmbed p q.1.left.1 *
              rightEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) q.1.right⁻¹ * q.2.left.1)
        refine (((continuous_nilpKernelSnd p).comp
          ((continuous_magnusTwoLeft p).comp continuous_fst)).add
          (((continuous_diagEmbed p).comp ((completedGroupAlgebra.continuous_of ℤ_[p]
            (AbelianQuot p)).comp ((continuous_magnusTwoRight p).comp continuous_fst).inv)).mul
            ((continuous_nilpKernelSnd p).comp
              ((continuous_magnusTwoLeft p).comp continuous_snd)))).add ?_
        exact ((continuous_leftEmbed p).comp
          ((continuous_nilpKernelFst p).comp
            ((continuous_magnusTwoLeft p).comp continuous_fst))).mul
          ((continuous_rightEmbed p).comp
            (((completedGroupAlgebra.continuous_of ℤ_[p] (AbelianQuot p)).comp
              ((continuous_magnusTwoRight p).comp continuous_fst).inv).mul
              ((continuous_nilpKernelFst p).comp
                ((continuous_magnusTwoLeft p).comp continuous_snd))))
    · simp only [SemidirectProduct.mul_right]
      exact ((continuous_magnusTwoRight p).comp continuous_fst).mul
        ((continuous_magnusTwoRight p).comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
      · simp only [SemidirectProduct.inv_left, nilpAct_apply, inv_inv, nilpKernel_inv_fst]
        exact ((completedGroupAlgebra.continuous_of ℤ_[p] (AbelianQuot p)).comp
          (continuous_magnusTwoRight p)).mul
          ((continuous_nilpKernelFst p).comp (continuous_magnusTwoLeft p)).neg
      · simp only [SemidirectProduct.inv_left, nilpAct_apply, inv_inv, nilpKernel_inv_snd]
        exact ((continuous_diagEmbed p).comp ((completedGroupAlgebra.continuous_of ℤ_[p]
          (AbelianQuot p)).comp (continuous_magnusTwoRight p))).mul
          (((continuous_nilpKernelSnd p).comp (continuous_magnusTwoLeft p)).neg.add
            (((continuous_leftEmbed p).comp
              ((continuous_nilpKernelFst p).comp (continuous_magnusTwoLeft p))).mul
              ((continuous_rightEmbed p).comp
                ((continuous_nilpKernelFst p).comp (continuous_magnusTwoLeft p)))))
    · simp only [SemidirectProduct.inv_right]
      exact (continuous_magnusTwoRight p).inv

private lemma isProP_magnusSemidirectTwo : IsProP p (MagnusSemidirectTwo p) :=
  isProP_of_exact_proP p (isProP_nilpKernel p)
    ((isProP_freeProP p (Fin 2)).quotient (derivedSubgroup p))
    SemidirectProduct.inl ((magnusTwoHomeomorph p).continuous_invFun.comp
      (continuous_id.prodMk continuous_const))
    SemidirectProduct.rightHom (continuous_magnusTwoRight p) SemidirectProduct.rightHom_surjective
    (fun x ↦ by
      rw [MonoidHom.mem_range]
      constructor
      · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
      · rintro ⟨n, rfl⟩; exact SemidirectProduct.rightHom_inl n)

private noncomputable def magnusLiftTwo : freeProPTwo p →ₜ* MagnusSemidirectTwo p :=
  freeProP.lift (isProP_magnusSemidirectTwo p) fun i ↦
    if i = 0 then SemidirectProduct.mk (⟨0, 0⟩ : NilpKernel p) (xBar p)
    else SemidirectProduct.mk (⟨1, 0⟩ : NilpKernel p) (yBar p)

@[simp]
private theorem magnusLiftTwo_of (i : Fin 2) :
    magnusLiftTwo p (freeProP.of i) =
      if i = 0 then SemidirectProduct.mk (⟨0, 0⟩ : NilpKernel p) (xBar p)
      else SemidirectProduct.mk (⟨1, 0⟩ : NilpKernel p) (yBar p) :=
  freeProP.lift_of _ _ i

private lemma magnusLiftTwo_proj_one (f : freeProPTwo p) :
    (magnusLiftTwo p f).left.1 = toAdd (magnusLiftOne p f).left ∧
      (magnusLiftTwo p f).right = (magnusLiftOne p f).right := by
  let proj : MagnusSemidirectTwo p →ₜ* MagnusSemidirectOne p :=
    { toFun := fun x ↦ SemidirectProduct.mk (ofAdd x.left.1) x.right
      map_one' := SemidirectProduct.ext rfl rfl
      map_mul' := fun x y ↦ SemidirectProduct.ext (by
        simp [SemidirectProduct.mul_left, nilpAct_apply, leftMulMulAut_apply, ofAdd_add]) rfl
      continuous_toFun := (magnusHomeomorph p).continuous_invFun.comp
        ((continuous_ofAdd.comp ((continuous_nilpKernelFst p).comp
          (continuous_magnusTwoLeft p))).prodMk (continuous_magnusTwoRight p)) }
  have heq : proj.comp (magnusLiftTwo p) = magnusLiftOne p :=
    freeProP.hom_ext fun i ↦ by
      fin_cases i
      · change SemidirectProduct.mk (ofAdd (magnusLiftTwo p (freeProP.of 0)).left.1)
          (magnusLiftTwo p (freeProP.of 0)).right = magnusLiftOne p (freeProP.of 0)
        rw [magnusLiftTwo_of, magnusLiftOne_of]; rfl
      · change SemidirectProduct.mk (ofAdd (magnusLiftTwo p (freeProP.of 1)).left.1)
          (magnusLiftTwo p (freeProP.of 1)).right = magnusLiftOne p (freeProP.of 1)
        rw [magnusLiftTwo_of, magnusLiftOne_of]; rfl
  have h := DFunLike.congr_fun heq f
  exact ⟨congrArg (fun z : MagnusSemidirectOne p ↦ toAdd z.left) h,
    congrArg SemidirectProduct.right h⟩

private lemma magnusLiftTwo_eq_one_of_mem_thirdDerived {d : freeProPTwo p}
    (hd : d ∈ thirdDerivedSubgroup p) : magnusLiftTwo p d = 1 := by
  have hle : thirdDerivedSubgroup p ≤ (magnusLiftTwo p).ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage (magnusLiftTwo p).continuous)
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [MonoidHom.mem_ker, map_commutatorElement]
    have ha1 : (magnusLiftTwo p a).right = 1 :=
      (magnusLiftTwo_proj_one p a).2.trans (magnusLiftOne_mem_range_inl_of_mem_derived p
        (secondDerivedSubgroup_le_derivedSubgroup p ha))
    have hb1 : (magnusLiftTwo p b).right = 1 :=
      (magnusLiftTwo_proj_one p b).2.trans (magnusLiftOne_mem_range_inl_of_mem_derived p hb)
    have ha_r : (magnusLiftTwo p a).left.1 = 0 := by
      rw [(magnusLiftTwo_proj_one p a).1, magnusLiftOne_eq_one_of_mem_secondDerived p ha]; rfl
    refine SemidirectProduct.ext ?_ ?_
    · refine NilpKernel.ext ?_ ?_
      · simp [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, SemidirectProduct.mul_right, ha1, hb1, ha_r]
      · simp [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, SemidirectProduct.mul_right, ha1, hb1, ha_r]
    · simp [commutatorElement_def, ha1, hb1]
  exact hle hd

private instance instIsScalarTower_quotientD2D3 :
    IsScalarTower ℤ_[p] (IwasawaAlgebraTwo p) (Additive (QuotientD2D3 p)) :=
  (isProP_quotientD2D3 p).isScalarTower_completedGroupAlgebraModule (AbelianQuot p)

private noncomputable def rawTheta :
    Additive (QuotientD2D3 p) →ₗ[ℤ_[p]] DiagIwasawaTwo p :=
  let fMul : QuotientD2D3 p →* Multiplicative (DiagIwasawaTwo p) :=
    QuotientGroup.lift ((thirdDerivedSubgroup p).subgroupOf (secondDerivedSubgroup p))
      { toFun := fun d ↦ ofAdd (magnusLiftTwo p (d : freeProPTwo p)).left.2
        map_one' := by simp
        map_mul' := fun d₁ d₂ ↦ by
          have h1 := (magnusLiftTwo_proj_one p d₁.1).2.trans
            (magnusLiftOne_mem_range_inl_of_mem_derived p
              (secondDerivedSubgroup_le_derivedSubgroup p d₁.2))
          have hr1 : (magnusLiftTwo p d₁.1).left.1 = 0 := by
            rw [(magnusLiftTwo_proj_one p d₁.1).1,
              magnusLiftOne_eq_one_of_mem_secondDerived p d₁.2]; rfl
          simp [map_mul, SemidirectProduct.mul_left, h1, hr1] }
      fun d hd ↦ by
        have h := magnusLiftTwo_eq_one_of_mem_thirdDerived p (Subgroup.mem_subgroupOf.mp hd)
        exact congrArg (fun z : MagnusSemidirectTwo p ↦ ofAdd z.left.2) h
  have hfMul_cont : Continuous fMul :=
    continuous_quot_lift _
      ((continuous_ofAdd.comp (((continuous_nilpKernelSnd p).comp
        (continuous_magnusTwoLeft p)).comp (magnusLiftTwo p).continuous)).comp
        continuous_subtype_val)
  { toFun := fun m ↦ toAdd (fMul (toMul m))
    map_add' := fun m₁ m₂ ↦ by simp [map_mul]
    map_smul' := fun c m ↦ by
      rw [RingHom.id_apply]
      let h1 : ℤ_[p] →+ DiagIwasawaTwo p :=
        { toFun := fun w ↦ toAdd (fMul (toMul (w • m)))
          map_zero' := by simp
          map_add' := fun w₁ w₂ ↦ by simp [add_smul, map_mul] }
      let h2 : ℤ_[p] →+ DiagIwasawaTwo p :=
        { toFun := fun w ↦ w • toAdd (fMul (toMul m))
          map_zero' := by simp
          map_add' := fun w₁ w₂ ↦ by simp [add_smul] }
      have hc1 : Continuous h1 := by
        let _ := continuousSMul_moduleQuotientD2D3 p
        have heq_fn : (h1 : ℤ_[p] → DiagIwasawaTwo p) =
            fun w : ℤ_[p] ↦
              toAdd (fMul (toMul (algebraMap ℤ_[p] (IwasawaAlgebraTwo p) w • m))) :=
          funext fun w ↦ by simp [h1, algebraMap_smul]
        rw [heq_fn]
        exact continuous_toAdd.comp (hfMul_cont.comp (continuous_ofMul.comp
          ((continuous_algebraMap ℤ_[p] (IwasawaAlgebraTwo p)).smul
            (continuous_const : Continuous fun _ : ℤ_[p] ↦ m))))
      have hc2 : Continuous h2 := continuous_id.smul continuous_const
      have hsub : ((AddSubmonoid.closure (Set.range (Nat.cast : ℕ → ℤ_[p]))) : Set ℤ_[p]) ⊆
          {w | h1 w = h2 w} := by
        intro w hw
        induction hw using AddSubmonoid.closure_induction with
        | mem _ hn =>
          obtain ⟨n, rfl⟩ := hn
          simp [h1, h2, Nat.cast_smul_eq_nsmul, map_pow]
        | zero => simp
        | add _ _ _ _ ih1 ih2 =>
          rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, ih1, ih2, map_add]
      have hdense :
          Dense ((AddSubmonoid.closure (Set.range (Nat.cast : ℕ → ℤ_[p]))) : Set ℤ_[p]) :=
        (PadicInt.denseRange_natCast (p := p)).mono AddSubmonoid.subset_closure
      have heq : h1 c = h2 c := by
        change c ∈ {w | h1 w = h2 w}
        rw [← (isClosed_eq hc1 hc2).closure_eq]
        exact closure_mono hsub (hdense.closure_eq ▸ Set.mem_univ c)
      exact heq }

private lemma continuous_rawTheta : Continuous (rawTheta p) :=
  continuous_toAdd.comp ((continuous_quot_lift _
    ((continuous_ofAdd.comp (((continuous_nilpKernelSnd p).comp
      (continuous_magnusTwoLeft p)).comp (magnusLiftTwo p).continuous)).comp
      continuous_subtype_val)).comp continuous_toMul)

private noncomputable def detElem : DiagIwasawaTwo p :=
  leftEmbed p (magnusDetectorConst p) * rightEmbed p (magnusDetectorConst p)

private lemma rawTheta_commBracket (r₁ r₂ : IwasawaAlgebraTwo p) :
    rawTheta p (commBracket p r₁ r₂) =
      (leftEmbed p r₁ * rightEmbed p r₂ - leftEmbed p r₂ * rightEmbed p r₁) * detElem p := by
  let w₁ : derivedSubgroup p :=
    Classical.choose (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₁).toMul))
  let w₂ : derivedSubgroup p :=
    Classical.choose (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₂).toMul))
  have hw₁_mk : QuotientGroup.mk w₁ = (freeCyclicActionEquiv p r₁).toMul :=
    Classical.choose_spec (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₁).toMul))
  have hw₂_mk : QuotientGroup.mk w₂ = (freeCyclicActionEquiv p r₂).toMul :=
    Classical.choose_spec (QuotientGroup.mk_surjective ((freeCyclicActionEquiv p r₂).toMul))
  have hw₁_r : (magnusLiftTwo p w₁.1).left.1 = r₁ * magnusDetectorConst p := by
    rw [(magnusLiftTwo_proj_one p w₁.1).1]
    have h1 : Additive.ofMul (QuotientGroup.mk w₁) = freeCyclicActionEquiv p r₁ :=
      Additive.toMul.injective hw₁_mk
    have hdet := congrArg (magnusQuotMap p) h1
    rw [freeCyclicActionEquiv_apply, map_smul, smul_eq_mul] at hdet
    have hu_det : magnusQuotMap p (uBar p) = magnusDetectorConst p := by
      change toAdd (magnusLiftOne p (commU p)).left = magnusDetectorConst p
      rw [magnusLiftOne_commU]; rfl
    rw [hu_det] at hdet; exact hdet
  have hw₂_r : (magnusLiftTwo p w₂.1).left.1 = r₂ * magnusDetectorConst p := by
    rw [(magnusLiftTwo_proj_one p w₂.1).1]
    have h2 : Additive.ofMul (QuotientGroup.mk w₂) = freeCyclicActionEquiv p r₂ :=
      Additive.toMul.injective hw₂_mk
    have hdet := congrArg (magnusQuotMap p) h2
    rw [freeCyclicActionEquiv_apply, map_smul, smul_eq_mul] at hdet
    have hu_det : magnusQuotMap p (uBar p) = magnusDetectorConst p := by
      change toAdd (magnusLiftOne p (commU p)).left = magnusDetectorConst p
      rw [magnusLiftOne_commU]; rfl
    rw [hu_det] at hdet; exact hdet
  have hw₁_1 : (magnusLiftTwo p w₁.1).right = 1 :=
    (magnusLiftTwo_proj_one p w₁.1).2.trans (magnusLiftOne_mem_range_inl_of_mem_derived p w₁.2)
  have hw₂_1 : (magnusLiftTwo p w₂.1).right = 1 :=
    (magnusLiftTwo_proj_one p w₂.1).2.trans (magnusLiftOne_mem_range_inl_of_mem_derived p w₂.2)
  change (magnusLiftTwo p (commElem (w₁ : freeProPTwo p) (w₂ : freeProPTwo p))).left.2 = _
  rw [commElem_def, map_mul, map_mul, map_mul, map_inv, map_inv]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
    SemidirectProduct.mul_right, hw₁_1, hw₂_1, map_one, inv_one, mul_one, MulAut.one_apply]
  simp only [nilpKernel_mul_snd, nilpKernel_mul_fst, nilpKernel_inv_snd, nilpKernel_inv_fst,
    hw₁_r, hw₂_r, map_add, map_neg, map_mul]
  dsimp only [detElem]
  apply (iwasawaTwoProdMvPowerSeriesEquiv p).injective
  simp only [map_add, map_neg, map_sub, map_mul]
  ring

private lemma rawTheta_mem_range_mul_detElem (m : Additive (QuotientD2D3 p)) :
    ∃ s : DiagIwasawaTwo p, rawTheta p m = s * detElem p := by
  let c := detElem p
  let I : AddSubgroup (DiagIwasawaTwo p) :=
    { carrier := Set.range (fun s : DiagIwasawaTwo p ↦ s * c)
      zero_mem' := ⟨0, zero_mul c⟩
      add_mem' := by rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩; exact ⟨s₁ + s₂, add_mul s₁ s₂ c⟩
      neg_mem' := by rintro _ ⟨s, rfl⟩; exact ⟨-s, neg_mul s c⟩ }
  have hI_closed : IsClosed (I : Set (DiagIwasawaTwo p)) :=
    (isCompact_range (continuous_id.mul continuous_const)).isClosed
  let Hsub : Subgroup (secondDerivedSubgroup p) :=
    { carrier := {d : secondDerivedSubgroup p |
        rawTheta p (Additive.ofMul (QuotientGroup.mk d : QuotientD2D3 p)) ∈ I}
      one_mem' := by
        change rawTheta p 0 ∈ I
        rw [map_zero]; exact I.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        have hq : Additive.ofMul (QuotientGroup.mk (a * b) : QuotientD2D3 p) =
            Additive.ofMul (QuotientGroup.mk a) + Additive.ofMul (QuotientGroup.mk b) := by
          simp [QuotientGroup.mk_mul]
        rw [Set.mem_ofPred_eq, hq, map_add]; exact I.add_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        have hq : Additive.ofMul (QuotientGroup.mk a⁻¹ : QuotientD2D3 p) =
            -(Additive.ofMul (QuotientGroup.mk a)) := by simp
        rw [Set.mem_ofPred_eq, hq, map_neg]; exact I.neg_mem ha }
  let HF : Subgroup (freeProPTwo p) := Hsub.map (secondDerivedSubgroup p).subtype
  have hHF_closed : IsClosed (HF : Set (freeProPTwo p)) := by
    let _ : CompactSpace (secondDerivedSubgroup p) :=
      isCompact_iff_compactSpace.mp (isClosed_secondDerivedSubgroup p).isCompact
    have hHsub_cl : IsClosed (Hsub : Set (secondDerivedSubgroup p)) :=
      hI_closed.preimage ((continuous_rawTheta p).comp
        (continuous_ofMul.comp QuotientGroup.continuous_mk))
    exact (hHsub_cl.isCompact.image continuous_subtype_val).isClosed
  have hcomm_mem : ⁅derivedSubgroup p, derivedSubgroup p⁆ ≤ HF := by
    rw [Subgroup.commutator_le]
    intro d₁ hd₁ d₂ hd₂
    have heq : ⁅d₁, d₂⁆ = commElem d₁⁻¹ d₂⁻¹ := by simp [commElem_def, commutatorElement_def]
    rw [heq]
    have hd12 : commElem d₁⁻¹ d₂⁻¹ ∈ secondDerivedSubgroup p :=
      Subgroup.le_topologicalClosure _
        (commElem_mem_commutator ((derivedSubgroup p).inv_mem hd₁)
          ((derivedSubgroup p).inv_mem hd₂))
    refine ⟨⟨commElem d₁⁻¹ d₂⁻¹, hd12⟩, ?_, rfl⟩
    let r₁ := (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨d₁⁻¹, (derivedSubgroup p).inv_mem hd₁⟩))
    let r₂ := (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨d₂⁻¹, (derivedSubgroup p).inv_mem hd₂⟩))
    have hbr := commBracket_eq_of_mk p (r₁ := r₁) (r₂ := r₂)
      (w₁ := ⟨d₁⁻¹, (derivedSubgroup p).inv_mem hd₁⟩)
      (w₂ := ⟨d₂⁻¹, (derivedSubgroup p).inv_mem hd₂⟩)
      ((freeCyclicActionEquiv p).apply_symm_apply _).symm
      ((freeCyclicActionEquiv p).apply_symm_apply _).symm
    change rawTheta p (Additive.ofMul (QuotientGroup.mk ⟨commElem d₁⁻¹ d₂⁻¹, hd12⟩)) ∈ I
    rw [← hbr, rawTheta_commBracket]
    exact ⟨leftEmbed p r₁ * rightEmbed p r₂ - leftEmbed p r₂ * rightEmbed p r₁, rfl⟩
  have hD2_le : secondDerivedSubgroup p ≤ HF :=
    Subgroup.topologicalClosure_minimal _ hcomm_mem hHF_closed
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective m
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨d', hd', hdd'⟩ := hD2_le d.2
  have heq : d' = d := Subtype.ext hdd'
  subst d'
  obtain ⟨s, hs⟩ := hd'
  exact ⟨s, hs.symm⟩

private lemma leftEmbed_injective : Function.Injective (leftEmbed p) := by
  let fstAlg : DiagIwasawaTwo p →ₐ[ℤ_[p]] IwasawaAlgebraTwo p :=
    completedGroupAlgebra.map ℤ_[p] (MonoidHom.fst (AbelianQuot p) (AbelianQuot p))
      continuous_fst
  have hcomp : ∀ r : IwasawaAlgebraTwo p, fstAlg (leftEmbed p r) = r := by
    intro r
    have hcont : Continuous (fun x : IwasawaAlgebraTwo p ↦ fstAlg (leftEmbed p x)) :=
      (completedGroupAlgebra.continuous_map ℤ_[p] _ _).comp (continuous_leftEmbed p)
    have hsub : ((Submodule.span ℤ_[p]
        (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
          Set (IwasawaAlgebraTwo p)) ⊆ {y | fstAlg (leftEmbed p y) = id y} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨g, rfl⟩ := hg
        change fstAlg (leftEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) =
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g
        rw [leftEmbed_of]
        exact completedGroupAlgebra.map_of ℤ_[p]
          (MonoidHom.fst (AbelianQuot p) (AbelianQuot p)) continuous_fst (g, 1)
      | zero => simp
      | add _ _ _ _ ih1 ih2 =>
        rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, map_add, ih1, ih2]; rfl
      | smul c x _ ih =>
        rw [Set.mem_ofPred_eq] at ih ⊢
        have hl : leftEmbed p (c • x) = c • leftEmbed p x :=
          map_smul (completedGroupAlgebra.map ℤ_[p]
            (MonoidHom.inl (AbelianQuot p) (AbelianQuot p))
            (continuous_id.prodMk continuous_const)) c x
        rw [hl, map_smul, ih]; rfl
    change r ∈ {y | fstAlg (leftEmbed p y) = id y}
    rw [← (isClosed_eq hcont continuous_id).closure_eq]
    exact closure_mono hsub
      ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
        Set.mem_univ r)
  intro r₁ r₂ h
  rw [← hcomp r₁, ← hcomp r₂, h]

private lemma rightEmbed_injective : Function.Injective (rightEmbed p) := by
  let sndAlg : DiagIwasawaTwo p →ₐ[ℤ_[p]] IwasawaAlgebraTwo p :=
    completedGroupAlgebra.map ℤ_[p] (MonoidHom.snd (AbelianQuot p) (AbelianQuot p))
      continuous_snd
  have hcomp : ∀ r : IwasawaAlgebraTwo p, sndAlg (rightEmbed p r) = r := by
    intro r
    have hcont : Continuous (fun x : IwasawaAlgebraTwo p ↦ sndAlg (rightEmbed p x)) :=
      (completedGroupAlgebra.continuous_map ℤ_[p] _ _).comp (continuous_rightEmbed p)
    have hsub : ((Submodule.span ℤ_[p]
        (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
          Set (IwasawaAlgebraTwo p)) ⊆ {y | sndAlg (rightEmbed p y) = id y} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨g, rfl⟩ := hg
        change sndAlg (rightEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) =
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g
        rw [rightEmbed_of]
        exact completedGroupAlgebra.map_of ℤ_[p]
          (MonoidHom.snd (AbelianQuot p) (AbelianQuot p)) continuous_snd (1, g)
      | zero => simp
      | add _ _ _ _ ih1 ih2 =>
        rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, map_add, ih1, ih2]; rfl
      | smul c x _ ih =>
        rw [Set.mem_ofPred_eq] at ih ⊢
        have hr : rightEmbed p (c • x) = c • rightEmbed p x :=
          map_smul (completedGroupAlgebra.map ℤ_[p]
            (MonoidHom.inr (AbelianQuot p) (AbelianQuot p))
            (continuous_const.prodMk continuous_id)) c x
        rw [hr, map_smul, ih]; rfl
    change r ∈ {y | sndAlg (rightEmbed p y) = id y}
    rw [← (isClosed_eq hcont continuous_id).closure_eq]
    exact closure_mono hsub
      ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
        Set.mem_univ r)
  intro r₁ r₂ h
  rw [← hcomp r₁, ← hcomp r₂, h]

private lemma detElem_mul_right_injective :
    Function.Injective (fun s : DiagIwasawaTwo p ↦ s * detElem p) := by
  intro s₁ s₂ h
  let Φ := iwasawaTwoProdMvPowerSeriesEquiv p
  have hsub : (s₁ - s₂) * (leftEmbed p (magnusDetectorConst p) *
      rightEmbed p (magnusDetectorConst p)) = 0 := by
    rw [sub_mul]; exact sub_eq_zero.mpr h
  have hΦ := congrArg Φ hsub
  rw [map_mul, map_mul, map_zero] at hΦ
  have hl0 : Φ (leftEmbed p (magnusDetectorConst p)) ≠ 0 := fun h0 ↦
    magnusDetectorConst_ne_zero p
      (leftEmbed_injective p ((Φ.injective (h0.trans (map_zero Φ).symm)).trans
        (map_zero (leftEmbed p)).symm))
  have hr0 : Φ (rightEmbed p (magnusDetectorConst p)) ≠ 0 := fun h0 ↦
    magnusDetectorConst_ne_zero p
      (rightEmbed_injective p ((Φ.injective (h0.trans (map_zero Φ).symm)).trans
        (map_zero (rightEmbed p)).symm))
  rcases mul_eq_zero.mp hΦ with hs | hlr
  · exact sub_eq_zero.mp (Φ.injective (hs.trans (map_zero Φ).symm))
  · rcases mul_eq_zero.mp hlr with hl | hr
    · exact absurd hl hl0
    · exact absurd hr hr0

private noncomputable def kzThetaAux :
    Additive (QuotientD2D3 p) →ₗ[ℤ_[p]] DiagIwasawaTwo p where
  toFun m := Classical.choose (rawTheta_mem_range_mul_detElem p m)
  map_add' m₁ m₂ := detElem_mul_right_injective p (by
    dsimp only
    rw [add_mul, ← Classical.choose_spec (rawTheta_mem_range_mul_detElem p m₁),
      ← Classical.choose_spec (rawTheta_mem_range_mul_detElem p m₂),
      ← Classical.choose_spec (rawTheta_mem_range_mul_detElem p (m₁ + m₂)), map_add])
  map_smul' c m := detElem_mul_right_injective p (by
    dsimp only
    rw [RingHom.id_apply, smul_mul_assoc,
      ← Classical.choose_spec (rawTheta_mem_range_mul_detElem p m),
      ← Classical.choose_spec (rawTheta_mem_range_mul_detElem p (c • m)), map_smul])

private lemma kzThetaAux_mul_detElem (m : Additive (QuotientD2D3 p)) :
    kzThetaAux p m * detElem p = rawTheta p m :=
  (Classical.choose_spec (rawTheta_mem_range_mul_detElem p m)).symm

private lemma kzThetaAux_commBracket (r₁ r₂ : IwasawaAlgebraTwo p) :
    kzThetaAux p (commBracket p r₁ r₂) =
      leftEmbed p r₁ * rightEmbed p r₂ - leftEmbed p r₂ * rightEmbed p r₁ :=
  detElem_mul_right_injective p
    ((kzThetaAux_mul_detElem p (commBracket p r₁ r₂)).trans (rawTheta_commBracket p r₁ r₂))

private lemma kzThetaAux_smul (r : IwasawaAlgebraTwo p) (m : Additive (QuotientD2D3 p)) :
    let _ := moduleQuotientD2D3 p
    kzThetaAux p (r • m) = kzThetaAux p m * diagEmbed p r := by
  refine detElem_mul_right_injective p ?_
  dsimp only
  rw [kzThetaAux_mul_detElem, mul_assoc, diagIwasawaTwo_mul_comm p (diagEmbed p r), ← mul_assoc,
    kzThetaAux_mul_detElem]
  have hG : ∀ g : AbelianQuot p, ∀ x : Additive (QuotientD2D3 p),
      rawTheta p (g • x) =
        rawTheta p x * diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) := by
    intro g x
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective (toMul x)
    have hd1 : (magnusLiftTwo p d.1).right = 1 :=
      (magnusLiftTwo_proj_one p d.1).2.trans
        (magnusLiftOne_mem_range_inl_of_mem_derived p
          (secondDerivedSubgroup_le_derivedSubgroup p d.2))
    have hdr : (magnusLiftTwo p d.1).left.1 = 0 := by
      rw [(magnusLiftTwo_proj_one p d.1).1, magnusLiftOne_eq_one_of_mem_secondDerived p d.2]; rfl
    have hfr : (magnusLiftTwo p f).right = (f : AbelianQuot p) :=
      (magnusLiftTwo_proj_one p f).2.trans (magnusLiftOne_right p f)
    have hAC : (magnusLiftTwo p f)⁻¹.left *
        nilpAct p (magnusLiftTwo p f).right⁻¹ (magnusLiftTwo p f).left = 1 := by
      have h1 : ((magnusLiftTwo p f)⁻¹ * magnusLiftTwo p f).left = 1 := by
        rw [inv_mul_cancel]; rfl
      rw [SemidirectProduct.mul_left, SemidirectProduct.inv_right] at h1
      exact h1
    have hmul_snd : ∀ A B C : NilpKernel p, B.1 = 0 → A * C = 1 → ((A * B) * C).2 = B.2 := by
      intro A B C hB1 hAC1
      have h1 : ((A * B) * C).2 = B.2 + (A * C).2 := by
        simp only [nilpKernel_mul_snd, nilpKernel_mul_fst, hB1, map_zero, mul_zero, add_zero]
        abel
      have hAC2 : (A * C).2 = 0 := by rw [hAC1]; rfl
      rw [h1, hAC2, add_zero]
    change (magnusLiftTwo p (f⁻¹ * (d : freeProPTwo p) * f)).left.2 =
      (magnusLiftTwo p (d : freeProPTwo p)).left.2 *
        diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p))
    rw [map_mul, map_mul, map_inv]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, hd1, mul_one]
    rw [hmul_snd _ _ _ (by simp [hdr]) hAC]
    simp only [nilpAct_apply, hfr, inv_inv]
    exact diagIwasawaTwo_mul_comm p _ _
  let φ₁ : IwasawaAlgebraTwo p →ₗ[ℤ_[p]] DiagIwasawaTwo p :=
    { toFun := fun s ↦ rawTheta p (s • m)
      map_add' := fun s₁ s₂ ↦ by simp [add_smul, map_add]
      map_smul' := fun c s ↦ by
        have hsm : (c • s) • m = c • (s • m) := by
          let _ : IsScalarTower ℤ_[p] (IwasawaAlgebraTwo p) (Additive (QuotientD2D3 p)) :=
            (isProP_quotientD2D3 p).isScalarTower_completedGroupAlgebraModule (Γ := AbelianQuot p)
          exact smul_assoc c s m
        rw [RingHom.id_apply, hsm, map_smul] }
  let φ₂ : IwasawaAlgebraTwo p →ₗ[ℤ_[p]] DiagIwasawaTwo p :=
    { toFun := fun s ↦ rawTheta p m * diagEmbed p s
      map_add' := fun s₁ s₂ ↦ by simp [map_add, mul_add]
      map_smul' := fun c s ↦ by
        have hd : diagEmbed p (c • s) = c • diagEmbed p s :=
          map_smul (completedGroupAlgebra.map ℤ_[p]
            ((MonoidHom.id (AbelianQuot p)).prod (MonoidHom.id (AbelianQuot p)))
            (continuous_id.prodMk continuous_id)) c s
        rw [RingHom.id_apply, hd, mul_smul_comm] }
  have hc₁ : Continuous φ₁ := (continuous_rawTheta p).comp
    ((continuousSMul_moduleQuotientD2D3 p).continuous_smul.comp
      (continuous_id.prodMk continuous_const))
  have hc₂ : Continuous φ₂ := continuous_const.mul (continuous_diagEmbed p)
  have hsub : ((Submodule.span ℤ_[p]
      (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
        Set (IwasawaAlgebraTwo p)) ⊆ {s | φ₁ s = φ₂ s} := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨g, rfl⟩ := hg
      change rawTheta p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g • m) =
        rawTheta p m * diagEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)
      rw [moduleQuotientD2D3_of_smul, hG g m]
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, map_add, ih1, ih2]
    | smul c _ _ ih =>
      rw [Set.mem_ofPred_eq] at ih ⊢; rw [map_smul, map_smul, ih]
  change r ∈ {s | φ₁ s = φ₂ s}
  rw [← (isClosed_eq hc₁ hc₂).closure_eq]
  exact closure_mono hsub
    ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
      Set.mem_univ r)

private lemma continuous_kzThetaAux : Continuous (kzThetaAux p) := by
  have hmul : Continuous (fun s : DiagIwasawaTwo p ↦ s * detElem p) :=
    (continuous_id : Continuous fun s : DiagIwasawaTwo p ↦ s).mul continuous_const
  have hmul_closed : IsClosedMap (fun s : DiagIwasawaTwo p ↦ s * detElem p) :=
    hmul.isClosedMap
  have hmul_emb : Topology.IsInducing (fun s : DiagIwasawaTwo p ↦ s * detElem p) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hmul (detElem_mul_right_injective p) hmul_closed).isInducing
  rw [hmul_emb.continuous_iff]
  have heq : ((fun s : DiagIwasawaTwo p ↦ s * detElem p) ∘ kzThetaAux p) =
      rawTheta p := funext (kzThetaAux_mul_detElem p)
  rw [heq]; exact continuous_rawTheta p

private lemma range_kzThetaAux :
    Set.range (kzThetaAux p) = Set.range (fun s : DiagIwasawaTwo p ↦ s - diagSwap p s) := by
  ext y
  constructor
  · rintro ⟨m, rfl⟩
    let I : AddSubgroup (DiagIwasawaTwo p) :=
      { carrier := Set.range (fun s : DiagIwasawaTwo p ↦ s - diagSwap p s)
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
          exact ⟨s₁ + s₂, by simp only [map_add]; abel⟩
        neg_mem' := by
          rintro _ ⟨s, rfl⟩
          exact ⟨-s, by simp only [map_neg]; abel⟩ }
    have hI_closed : IsClosed (I : Set (DiagIwasawaTwo p)) :=
      (isCompact_range (continuous_id.sub (continuous_diagSwap p))).isClosed
    let Hsub : Subgroup (secondDerivedSubgroup p) :=
      { carrier := {d : secondDerivedSubgroup p |
          kzThetaAux p (Additive.ofMul (QuotientGroup.mk d : QuotientD2D3 p)) ∈ I}
        one_mem' := by
          change kzThetaAux p 0 ∈ I
          rw [map_zero]; exact I.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by
          have hq : Additive.ofMul (QuotientGroup.mk (a * b) : QuotientD2D3 p) =
              Additive.ofMul (QuotientGroup.mk a) + Additive.ofMul (QuotientGroup.mk b) := by
            simp [QuotientGroup.mk_mul]
          rw [Set.mem_ofPred_eq, hq, map_add]; exact I.add_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          have hq : Additive.ofMul (QuotientGroup.mk a⁻¹ : QuotientD2D3 p) =
              -(Additive.ofMul (QuotientGroup.mk a)) := by simp
          rw [Set.mem_ofPred_eq, hq, map_neg]; exact I.neg_mem ha }
    let HF : Subgroup (freeProPTwo p) := Hsub.map (secondDerivedSubgroup p).subtype
    have hHF_closed : IsClosed (HF : Set (freeProPTwo p)) := by
      let _ : CompactSpace (secondDerivedSubgroup p) :=
        isCompact_iff_compactSpace.mp (isClosed_secondDerivedSubgroup p).isCompact
      have hHsub_cl : IsClosed (Hsub : Set (secondDerivedSubgroup p)) :=
        hI_closed.preimage ((continuous_kzThetaAux p).comp
          (continuous_ofMul.comp QuotientGroup.continuous_mk))
      exact (hHsub_cl.isCompact.image continuous_subtype_val).isClosed
    have hcomm_mem : ⁅derivedSubgroup p, derivedSubgroup p⁆ ≤ HF := by
      rw [Subgroup.commutator_le]
      intro d₁ hd₁ d₂ hd₂
      have heq : ⁅d₁, d₂⁆ = commElem d₁⁻¹ d₂⁻¹ := by simp [commElem_def, commutatorElement_def]
      rw [heq]
      have hd12 : commElem d₁⁻¹ d₂⁻¹ ∈ secondDerivedSubgroup p :=
        Subgroup.le_topologicalClosure _
          (commElem_mem_commutator ((derivedSubgroup p).inv_mem hd₁)
            ((derivedSubgroup p).inv_mem hd₂))
      refine ⟨⟨commElem d₁⁻¹ d₂⁻¹, hd12⟩, ?_, rfl⟩
      let r₁ := (freeCyclicActionEquiv p).symm
        (Additive.ofMul (QuotientGroup.mk ⟨d₁⁻¹, (derivedSubgroup p).inv_mem hd₁⟩))
      let r₂ := (freeCyclicActionEquiv p).symm
        (Additive.ofMul (QuotientGroup.mk ⟨d₂⁻¹, (derivedSubgroup p).inv_mem hd₂⟩))
      have hbr := commBracket_eq_of_mk p (r₁ := r₁) (r₂ := r₂)
        (w₁ := ⟨d₁⁻¹, (derivedSubgroup p).inv_mem hd₁⟩)
        (w₂ := ⟨d₂⁻¹, (derivedSubgroup p).inv_mem hd₂⟩)
        ((freeCyclicActionEquiv p).apply_symm_apply _).symm
        ((freeCyclicActionEquiv p).apply_symm_apply _).symm
      change kzThetaAux p (Additive.ofMul (QuotientGroup.mk ⟨commElem d₁⁻¹ d₂⁻¹, hd12⟩)) ∈ I
      rw [← hbr, kzThetaAux_commBracket]
      refine ⟨leftEmbed p r₁ * rightEmbed p r₂, ?_⟩
      dsimp only
      rw [map_mul, diagSwap_leftEmbed, diagSwap_rightEmbed,
        diagIwasawaTwo_mul_comm p (rightEmbed p r₁)]
    have hD2_le : secondDerivedSubgroup p ≤ HF :=
      Subgroup.topologicalClosure_minimal _ hcomm_mem hHF_closed
    obtain ⟨q, rfl⟩ := Additive.ofMul.surjective m
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨d', hd', hdd'⟩ := hD2_le d.2
    have heq : d' = d := Subtype.ext hdd'
    subst heq; exact hd'
  · rintro ⟨s, rfl⟩
    let Rng : Submodule ℤ_[p] (DiagIwasawaTwo p) :=
      { carrier := Set.range (kzThetaAux p)
        zero_mem' := ⟨0, map_zero (kzThetaAux p)⟩
        add_mem' := by
          rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩; exact ⟨m₁ + m₂, map_add (kzThetaAux p) m₁ m₂⟩
        smul_mem' := by
          rintro c _ ⟨m, rfl⟩; exact ⟨c • m, map_smul (kzThetaAux p) c m⟩ }
    have hRng_closed : IsClosed (Rng : Set (DiagIwasawaTwo p)) :=
      (isCompact_range (continuous_kzThetaAux p)).isClosed
    have hgens : ∀ g₁ g₂ : AbelianQuot p,
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂) -
          diagSwap p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂)) ∈
            Rng := by
      intro g₁ g₂
      have hof : ∀ a b : AbelianQuot p,
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (a, b) =
            leftEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) a) *
              rightEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) b) := fun a b ↦ by
        rw [leftEmbed_of, rightEmbed_of, ← map_mul]
        simp
      rw [diagSwap_of, hof g₁ g₂, hof g₂ g₁]
      refine ⟨commBracket p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)
        (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂), ?_⟩
      exact kzThetaAux_commBracket p _ _
    let L : DiagIwasawaTwo p →ₗ[ℤ_[p]] DiagIwasawaTwo p :=
      { toFun := fun x ↦ x - diagSwap p x
        map_add' := fun x y ↦ by simp only [map_add]; abel
        map_smul' := fun c x ↦ by simp only [RingHom.id_apply, map_smul, smul_sub] }
    have hL_cont : Continuous L := continuous_id.sub (continuous_diagSwap p)
    have hsub : ((Submodule.span ℤ_[p]
        (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)))) :
          Set (DiagIwasawaTwo p)) ⊆ {x | L x ∈ Rng} := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨⟨g₁, g₂⟩, rfl⟩ := hg
        exact hgens g₁ g₂
      | zero =>
        change L 0 ∈ Rng; rw [map_zero]; exact Rng.zero_mem
      | add _ _ _ _ ih1 ih2 =>
        rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add]; exact Rng.add_mem ih1 ih2
      | smul c _ _ ih =>
        rw [Set.mem_ofPred_eq] at ih ⊢; rw [map_smul]; exact Rng.smul_mem c ih
    have hL_closed : IsClosed {x : DiagIwasawaTwo p | L x ∈ Rng} :=
      hRng_closed.preimage hL_cont
    change s ∈ {x : DiagIwasawaTwo p | L x ∈ Rng}
    rw [← hL_closed.closure_eq]
    exact closure_mono hsub
      ((completedGroupAlgebra.dense_span_range_of ℤ_[p]
        (AbelianQuot p × AbelianQuot p)).closure_eq ▸ Set.mem_univ s)

/-- Existence of the canonical continuous `ℤ_[p]`-linear embedding `Θ : M₂ → S`
(**Proposition `\ref{KZprop}`**). -/
theorem exists_kzTheta :
    ∃ f : Additive (QuotientD2D3 p) →ₗ[ℤ_[p]] DiagIwasawaTwo p,
      Continuous f ∧
      (∀ r₁ r₂ : IwasawaAlgebraTwo p,
        f (commBracket p r₁ r₂) =
          leftEmbed p r₁ * rightEmbed p r₂ - leftEmbed p r₂ * rightEmbed p r₁) ∧
      (∀ (r : IwasawaAlgebraTwo p) (m : Additive (QuotientD2D3 p)),
        let _ := moduleQuotientD2D3 p
        f (r • m) = f m * diagEmbed p r) ∧
      Set.range f = Set.range (fun s : DiagIwasawaTwo p ↦ s - diagSwap p s) :=
  ⟨kzThetaAux p, continuous_kzThetaAux p, kzThetaAux_commBracket p,
    kzThetaAux_smul p, range_kzThetaAux p⟩

/-- **Proposition `\ref{KZprop}`**: The canonical continuous `ℤ_[p]`-linear embedding
`Θ : M₂ = Additive (QuotientD2D3 p) →ₗ[ℤ_[p]] DiagIwasawaTwo p` satisfying
`Θ([w₁, w₂]) = r₁(1) r₂(2) - r₂(1) r₁(2)` for `wᵢ ≡ ũ rᵢ (mod D₂)`. -/
noncomputable def kzTheta :
    Additive (QuotientD2D3 p) →ₗ[ℤ_[p]] DiagIwasawaTwo p :=
  Classical.choose (exists_kzTheta p)

/-- `kzTheta p` is continuous in the profinite topology on `Additive (QuotientD2D3 p)` and the
product topology on `DiagIwasawaTwo p`. -/
theorem continuous_kzTheta : Continuous (kzTheta p) :=
  (Classical.choose_spec (exists_kzTheta p)).1

/-- **Proposition `\ref{KZprop}` (`\ref{sigmasum}`)**:
`Θ([ũ r₁, ũ r₂]) = r₁(1) r₂(2) - r₂(1) r₁(2)` in `DiagIwasawaTwo p`. -/
theorem kzTheta_commBracket (r₁ r₂ : IwasawaAlgebraTwo p) :
    kzTheta p (commBracket p r₁ r₂) =
      leftEmbed p r₁ * rightEmbed p r₂ - leftEmbed p r₂ * rightEmbed p r₁ :=
  (Classical.choose_spec (exists_kzTheta p)).2.1 r₁ r₂

/-- Equivariance of `kzTheta` for the `IwasawaAlgebraTwo p`-action (`main.tex` line 575):
`Θ(b · r) = Θ(b) * r̂`. -/
theorem kzTheta_smul (r : IwasawaAlgebraTwo p) (m : Additive (QuotientD2D3 p)) :
    let _ := moduleQuotientD2D3 p
    kzTheta p (r • m) = kzTheta p m * diagEmbed p r :=
  (Classical.choose_spec (exists_kzTheta p)).2.2.1 r m

/-- **Equation (`\ref{MthetaSzeta}`)**: `im(kzTheta p) = S(1 - γ)` in `DiagIwasawaTwo p`. -/
theorem range_kzTheta :
    Set.range (kzTheta p) = Set.range (fun s : DiagIwasawaTwo p ↦ s - diagSwap p s) :=
  (Classical.choose_spec (exists_kzTheta p)).2.2.2

end KZEmbedding

end Papers.arxiv_2505_04816

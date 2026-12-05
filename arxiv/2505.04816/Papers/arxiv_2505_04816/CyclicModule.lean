module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2505_04816.ModuleStructure

/-!
# Free Cyclic Structure of $M_1 = D/D_2$ (Proposition `\ref{P1}`(i))

This module formalizes Proposition `\ref{P1}`(i) of Dan Segal's
*On some relatively free pro-$p$ groups* (`arXiv:2505.04816`, Subsection 3.1 `\label{Mnstruct}`):
$M_1 = D/D_2$ is a free cyclic $R = \mathbb{Z}_p[[X]]$-module on $\widetilde{u} = [y, x] D_2$,
yielding an $R$-linear isomorphism $R \simeq_R M_1$ sending $r \mapsto r \cdot \widetilde{u}$.

## Main declarations

* `Papers.arxiv_2505_04816.uBar`: the generator $\widetilde{u} = [y, x] D_2 \in M_1$.
* `Papers.arxiv_2505_04816.freeCyclicActionEquiv`: Proposition `\ref{P1}`(i),
  `IwasawaAlgebraTwo p ≃ₗ[IwasawaAlgebraTwo p] Additive (QuotientD1D2 p)`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Subsection 3.1 `\label{Mnstruct}`,
  lines 435–439): `uBar`, `freeCyclicActionEquiv` (Proposition `\ref{P1}`(i)).

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

section ProPTools

variable (p : ℕ) [Fact p.Prime]

theorem isProP_multiplicative_mvPowerSeries (n : ℕ) :
    IsProP p (Multiplicative (MvPowerSeries (Fin n) ℤ_[p])) := by
  let e : Multiplicative (MvPowerSeries (Fin n) ℤ_[p]) ≃ₜ*
      Multiplicative ((Fin n →₀ ℕ) → ℤ_[p]) :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  exact (isProP_multiplicative_pi_padicInt p (Fin n →₀ ℕ)).of_equiv e.symm

theorem isProP_multiplicative_iwasawaAlgebraTwo :
    IsProP p (Multiplicative (IwasawaAlgebraTwo p)) := by
  have hcomp : CompactSpace (MvPowerSeries (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace ((Fin 2 →₀ ℕ) → ℤ_[p]))
  have hsymm_cont : Continuous (iwasawaTwoMvPowerSeriesEquiv p).symm := by
    have heq : ⇑(iwasawaTwoMvPowerSeriesEquiv p).symm =
        ⇑(completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotTopEquiv p).symm) ∘
          ⇑(mvEvalCoord p 2) := by
      funext x
      rw [iwasawaTwoMvPowerSeriesEquiv_def, AlgEquiv.symm_trans_apply,
        completedGroupAlgebra.domCongr_symm]
      rfl
    rw [heq]
    have hdom : Continuous (completedGroupAlgebra.domCongr ℤ_[p] (abelianQuotTopEquiv p).symm) := by
      rw [completedGroupAlgebra.coe_domCongr]
      exact completedGroupAlgebra.continuous_map ℤ_[p] _ _
    exact hdom.comp (MvPowerSeries.continuous_aeval (R := ℤ_[p]) (evalCoordHasEval p 2))
  let hHomeo : MvPowerSeries (Fin 2) ℤ_[p] ≃ₜ IwasawaAlgebraTwo p :=
    hsymm_cont.homeoOfEquivCompactToT2 (f := (iwasawaTwoMvPowerSeriesEquiv p).symm.toEquiv)
  let e : Multiplicative (MvPowerSeries (Fin 2) ℤ_[p]) ≃ₜ*
      Multiplicative (IwasawaAlgebraTwo p) :=
    { toFun := fun x ↦ ofAdd (hHomeo (toAdd x))
      invFun := fun y ↦ ofAdd (hHomeo.symm (toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by
        change ofAdd ((iwasawaTwoMvPowerSeriesEquiv p).symm (toAdd x + toAdd y)) =
          ofAdd ((iwasawaTwoMvPowerSeriesEquiv p).symm (toAdd x) +
            (iwasawaTwoMvPowerSeriesEquiv p).symm (toAdd y))
        rw [map_add]
      continuous_toFun := continuous_ofAdd.comp (hHomeo.continuous.comp continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (hHomeo.symm.continuous.comp continuous_toAdd) }
  exact (isProP_multiplicative_mvPowerSeries p 2).of_equiv e

theorem isProP_of_exact_proP
    {N E Q : Type*} [Group N] [TopologicalSpace N]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (hN : IsProP p N) (hQ : IsProP p Q)
    (ι : N →* E) (hι_cont : Continuous ι)
    (π : E →* Q) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hex : ∀ x : E, π x = 1 ↔ x ∈ ι.range) :
    IsProP p E := by
  rw [isProP_iff]
  intro U
  let UQ_sub : Subgroup Q := U.toSubgroup.map π
  have hUQ_norm : UQ_sub.Normal := ⟨fun y hy q ↦ by
    obtain ⟨g, rfl⟩ := hπ_surj q
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨g * u * g⁻¹, U.isNormal'.conj_mem u hu g, by simp⟩⟩
  have hUQ_open : IsOpen (UQ_sub : Set Q) := by
    have hqmap : Topology.IsQuotientMap π :=
      (Continuous.isClosedMap hπ_cont).isQuotientMap hπ_cont hπ_surj
    rw [← hqmap.isOpen_preimage]
    have hpre : π ⁻¹' (UQ_sub : Set Q) =
        ⋃ n : N, (fun x : E ↦ (ι n)⁻¹ * x) ⁻¹' (U.toSubgroup : Set E) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, UQ_sub, Subgroup.mem_map, Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu, hux⟩
        have hmem : x * u⁻¹ ∈ ι.range :=
          (hex (x * u⁻¹)).mp (by rw [map_mul, map_inv, hux, mul_inv_cancel])
        obtain ⟨n, hn⟩ := hmem
        refine ⟨n, ?_⟩
        have hxu : (ι n)⁻¹ * x = u := by rw [hn]; group
        rwa [hxu]
      · rintro ⟨n, hn⟩
        refine ⟨(ι n)⁻¹ * x, hn, ?_⟩
        rw [map_mul, map_inv, (hex (ι n)).mpr ⟨n, rfl⟩, inv_one, one_mul]
    rw [hpre]
    exact isOpen_iUnion fun n ↦ U.isOpen.preimage (continuous_const.mul continuous_id)
  let UQ : OpenNormalSubgroup Q :=
    { toOpenSubgroup := ⟨UQ_sub, hUQ_open⟩
      isNormal' := hUQ_norm }
  have hQUQ : IsPGroup p (Q ⧸ UQ.toSubgroup) := isProP_iff.mp hQ UQ
  let q : E ⧸ U.toSubgroup →* Q ⧸ UQ.toSubgroup :=
    QuotientGroup.map U.toSubgroup UQ.toSubgroup π (Subgroup.le_comap_map π U.toSubgroup)
  have hq_surj : Function.Surjective q :=
    QuotientGroup.map_surjective_of_surjective U.toSubgroup UQ.toSubgroup π
      ((QuotientGroup.mk'_surjective UQ.toSubgroup).comp hπ_surj)
      (Subgroup.le_comap_map π U.toSubgroup)
  let fN : N →* E ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp ι
  have hfN_open : IsOpen (fN.ker : Set N) := by
    have hker : (fN.ker : Set N) = ι ⁻¹' (U.toSubgroup : Set E) := by
      ext n; simp [fN, QuotientGroup.eq_one_iff]
    rw [hker]; exact U.isOpen.preimage hι_cont
  have hfN_p : IsPGroup p fN.range := hN.isPGroup_range fN hfN_open
  have hker_eq : q.ker = fN.range := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    simp only [MonoidHom.mem_ker, q, QuotientGroup.map_mk, QuotientGroup.eq_one_iff,
      UQ, UQ_sub, Subgroup.mem_map, MonoidHom.mem_range, fN, MonoidHom.coe_comp,
      Function.comp_apply, QuotientGroup.mk'_apply]
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨n, hn⟩ := (hex (x * u⁻¹)).mp (by rw [map_mul, map_inv, hux, mul_inv_cancel])
      refine ⟨n, QuotientGroup.eq.mpr ?_⟩
      have heq : (ι n)⁻¹ * x = u := by rw [hn]; group
      rwa [heq]
    · rintro ⟨n, hn⟩
      have hu : (ι n)⁻¹ * x ∈ U.toSubgroup := QuotientGroup.eq.mp hn
      refine ⟨(ι n)⁻¹ * x, hu, ?_⟩
      rw [map_mul, map_inv, (hex (ι n)).mpr ⟨n, rfl⟩, inv_one, one_mul]
  let _ : Finite (E ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let _ : Fintype (E ⧸ U.toSubgroup) := Fintype.ofFinite _
  let _ : Finite (Q ⧸ UQ.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ UQ.isOpen
  let _ : Fintype (Q ⧸ UQ.toSubgroup) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hfN_p
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQUQ
  rw [← hker_eq] at ha
  have hrange_eq : q.range = ⊤ := MonoidHom.range_eq_top.mpr hq_surj
  have hcard_range : Nat.card q.range = Nat.card (Q ⧸ UQ.toSubgroup) := by
    rw [hrange_eq]; exact Nat.card_congr (Equiv.Set.univ _)
  have hmul := Subgroup.index_mul_card q.ker
  rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange q).toEquiv,
    hcard_range, ha, hb, ← pow_add] at hmul
  exact IsPGroup.of_card hmul.symm

end ProPTools

/-! ### Proposition `\ref{P1}`(i): Free Cyclic $R$-Module Structure on $M_1 = D/D_2$ -/

section FreeCyclicModule

attribute [local instance] moduleQuotientD1D2

variable (p : ℕ) [Fact p.Prime]

private instance : T2Space (AbelianQuot p) :=
  Homeomorph.t2Space (abelianQuotTopEquiv p).symm.toHomeomorph

private instance : CompactSpace (AbelianQuot p) :=
  Homeomorph.compactSpace (abelianQuotTopEquiv p).symm.toHomeomorph

/-- The generator `ũ = [y, x] D₂` of `M₁ = Additive (QuotientD1D2 p)`. -/
noncomputable def uBar : Additive (QuotientD1D2 p) :=
  Additive.ofMul (QuotientGroup.mk
    ⟨commU p, Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩)

omit [Fact p.Prime] in
theorem uBar_def :
    uBar p = Additive.ofMul (QuotientGroup.mk
      ⟨commU p, Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩) := rfl

/-- Left-multiplication action of `X = F / D` on `R = ℤ_p[[X]]` via `g⁻¹` for the Magnus
semidirect product. -/
noncomputable def leftMulMulAut :
    AbelianQuot p →* MulAut (Multiplicative (IwasawaAlgebraTwo p)) where
  toFun g :=
    { toFun := fun x ↦ ofAdd (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * toAdd x)
      invFun := fun x ↦ ofAdd (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g * toAdd x)
      left_inv := fun x ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
          ofAdd_toAdd]
      right_inv := fun x ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
          ofAdd_toAdd]
      map_mul' := fun x y ↦ by simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by
    have hcomm : g₂⁻¹ * g₁⁻¹ = g₁⁻¹ * g₂⁻¹ :=
      (abelianQuotTopEquiv p).injective (by simp [mul_comm])
    simp [mul_inv_rev, map_mul, mul_assoc, hcomm]

@[simp]
theorem leftMulMulAut_apply (g : AbelianQuot p) (x : Multiplicative (IwasawaAlgebraTwo p)) :
    leftMulMulAut p g x =
      ofAdd (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g⁻¹ * toAdd x) := rfl

/-- Magnus semidirect product `R ⋊ X` used to prove freeness of `M₁ = D / D₂`. -/
abbrev MagnusSemidirectOne : Type :=
  SemidirectProduct (Multiplicative (IwasawaAlgebraTwo p)) (AbelianQuot p) (leftMulMulAut p)

noncomputable instance : TopologicalSpace (MagnusSemidirectOne p) :=
  TopologicalSpace.induced (fun x : MagnusSemidirectOne p ↦ (x.left, x.right)) inferInstance

/-- Homeomorphism between `MagnusSemidirectOne p` and `Multiplicative R × X`. -/
noncomputable def magnusHomeomorph :
    MagnusSemidirectOne p ≃ₜ Multiplicative (IwasawaAlgebraTwo p) × AbelianQuot p where
  toFun x := (x.left, x.right)
  invFun q := SemidirectProduct.mk q.1 q.2
  left_inv x := by ext <;> rfl
  right_inv q := by ext <;> rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace (MagnusSemidirectOne p) := by
  have h1 : CompactSpace (Multiplicative (IwasawaAlgebraTwo p)) :=
    inferInstanceAs (CompactSpace (IwasawaAlgebraTwo p))
  exact (magnusHomeomorph p).symm.compactSpace

instance : TotallyDisconnectedSpace (MagnusSemidirectOne p) :=
  Homeomorph.totallyDisconnectedSpace (magnusHomeomorph p).symm

theorem continuous_magnusLeft :
    Continuous (fun x : MagnusSemidirectOne p ↦ x.left) :=
  continuous_fst.comp (magnusHomeomorph p).continuous

theorem continuous_magnusRight :
    Continuous (fun x : MagnusSemidirectOne p ↦ x.right) :=
  continuous_snd.comp (magnusHomeomorph p).continuous

instance : IsTopologicalGroup (MagnusSemidirectOne p) where
  continuous_mul := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · simp only [SemidirectProduct.mul_left, leftMulMulAut_apply]
      refine continuous_ofAdd.comp ((continuous_toAdd.comp
        ((continuous_magnusLeft p).comp continuous_fst)).add ?_)
      exact ((completedGroupAlgebra.continuous_of ℤ_[p] (AbelianQuot p)).comp
        ((continuous_magnusRight p).comp continuous_fst).inv).mul
        (continuous_toAdd.comp ((continuous_magnusLeft p).comp continuous_snd))
    · simp only [SemidirectProduct.mul_right]
      exact ((continuous_magnusRight p).comp continuous_fst).mul
        ((continuous_magnusRight p).comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · simp only [SemidirectProduct.inv_left, leftMulMulAut_apply]
      refine continuous_ofAdd.comp ?_
      exact ((completedGroupAlgebra.continuous_of ℤ_[p] (AbelianQuot p)).comp
        (continuous_magnusRight p).inv.inv).mul
        (continuous_toAdd.comp (continuous_magnusLeft p)).neg
    · simp only [SemidirectProduct.inv_right]
      exact (continuous_magnusRight p).inv

lemma isProP_magnusSemidirectOne : IsProP p (MagnusSemidirectOne p) :=
  isProP_of_exact_proP p (isProP_multiplicative_iwasawaAlgebraTwo p)
    ((isProP_freeProP p (Fin 2)).quotient (derivedSubgroup p))
    SemidirectProduct.inl ((magnusHomeomorph p).continuous_invFun.comp
      (continuous_id.prodMk continuous_const))
    SemidirectProduct.rightHom (continuous_magnusRight p) SemidirectProduct.rightHom_surjective
    (fun x ↦ by
      rw [MonoidHom.mem_range]
      constructor
      · intro hx; exact ⟨x.left, SemidirectProduct.ext rfl hx.symm⟩
      · rintro ⟨n, rfl⟩; simp)

/-- Universal continuous homomorphism `F →* R ⋊ X` sending `x ↦ (0, x̄)` and `y ↦ (1, ȳ)`. -/
noncomputable def magnusLiftOne : freeProPTwo p →ₜ* MagnusSemidirectOne p :=
  freeProP.lift (isProP_magnusSemidirectOne p) fun i ↦
    if i = 0 then SemidirectProduct.mk (ofAdd 0) (xBar p)
    else SemidirectProduct.mk (ofAdd 1) (yBar p)

@[simp]
theorem magnusLiftOne_of (i : Fin 2) :
    magnusLiftOne p (freeProP.of i) =
      if i = 0 then SemidirectProduct.mk (ofAdd 0) (xBar p)
      else SemidirectProduct.mk (ofAdd 1) (yBar p) :=
  freeProP.lift_of _ _ i

lemma magnusLiftOne_right (f : freeProPTwo p) :
    (magnusLiftOne p f).right = (f : AbelianQuot p) := by
  let rHom : MagnusSemidirectOne p →ₜ* AbelianQuot p :=
    { toMonoidHom := SemidirectProduct.rightHom
      continuous_toFun := continuous_magnusRight p }
  let lhs : freeProPTwo p →ₜ* AbelianQuot p := rHom.comp (magnusLiftOne p)
  let rhs : freeProPTwo p →ₜ* AbelianQuot p :=
    { toMonoidHom := QuotientGroup.mk' (derivedSubgroup p)
      continuous_toFun := QuotientGroup.continuous_mk }
  have heq : lhs = rhs := freeProP.hom_ext fun i ↦ by
    fin_cases i
    · change (magnusLiftOne p (freeProP.of 0)).right = (genX p : AbelianQuot p)
      rw [magnusLiftOne_of]; rfl
    · change (magnusLiftOne p (freeProP.of 1)).right = (genY p : AbelianQuot p)
      rw [magnusLiftOne_of]; rfl
  exact DFunLike.congr_fun heq f

/-- Image `ȳ * (x̄ - 1) ∈ R` of `u = [y, x]` under the Magnus lift. -/
noncomputable def magnusDetectorConst : IwasawaAlgebraTwo p :=
  completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p) *
    (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1)

lemma magnusDetectorConst_ne_zero : magnusDetectorConst p ≠ 0 := by
  intro h0
  let Φ := iwasawaTwoMvPowerSeriesEquiv p
  have hx : xBar p = (genX p : AbelianQuot p) := rfl
  have h1 : completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (xBar p) - 1 = 0 := by
    have hmul := congrArg
      (fun z ↦ completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p)⁻¹ * z) h0
    simp only [magnusDetectorConst, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      one_mul, mul_zero] at hmul
    exact hmul
  have hΦ := congrArg Φ h1
  rw [hx, map_sub, map_one, map_zero, iwasawaTwoMvPowerSeriesEquiv_genX] at hΦ
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) hΦ
  simp at hc

lemma magnusLiftOne_commU :
    magnusLiftOne p (commU p) = SemidirectProduct.mk (ofAdd (magnusDetectorConst p)) 1 := by
  have hx : magnusLiftOne p (genX p) = SemidirectProduct.mk (ofAdd 0) (xBar p) := by
    simp [genX_def, magnusLiftOne_of]
  have hy : magnusLiftOne p (genY p) = SemidirectProduct.mk (ofAdd 1) (yBar p) := by
    simp [genY_def, magnusLiftOne_of]
  have hcomm_xy : (yBar p)⁻¹ * (xBar p)⁻¹ = (xBar p)⁻¹ * (yBar p)⁻¹ := by
    rw [xBar_def, yBar_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    exact Subgroup.le_topologicalClosure _
      (by simpa [commElem_def, mul_assoc] using
        commElem_mem_commutator (Subgroup.mem_top (genX p)⁻¹) (Subgroup.mem_top (genY p)⁻¹))
  have hyx : (SemidirectProduct.mk (ofAdd (1 : IwasawaAlgebraTwo p)) (yBar p) :
      MagnusSemidirectOne p) *
      (SemidirectProduct.mk (ofAdd (0 : IwasawaAlgebraTwo p)) (xBar p) :
      MagnusSemidirectOne p) =
      (SemidirectProduct.mk (ofAdd (1 : IwasawaAlgebraTwo p)) (yBar p * xBar p) :
      MagnusSemidirectOne p) := by
    refine SemidirectProduct.ext ?_ rfl
    simp [SemidirectProduct.mul_left, leftMulMulAut_apply]
  have hyinv : (SemidirectProduct.mk (ofAdd (1 : IwasawaAlgebraTwo p)) (yBar p) :
      MagnusSemidirectOne p)⁻¹ =
      (SemidirectProduct.mk (ofAdd (-completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (yBar p)))
        (yBar p)⁻¹ : MagnusSemidirectOne p) := by
    refine inv_eq_iff_mul_eq_one.mpr (SemidirectProduct.ext ?_ (mul_inv_cancel _))
    simp only [SemidirectProduct.mul_left, leftMulMulAut_apply, toAdd_ofAdd, mul_neg, ← map_mul,
      inv_mul_cancel, map_one, ← ofAdd_add, add_neg_cancel, ofAdd_zero, SemidirectProduct.one_left]
  have hxinv : (SemidirectProduct.mk (ofAdd (0 : IwasawaAlgebraTwo p)) (xBar p) :
      MagnusSemidirectOne p)⁻¹ =
      (SemidirectProduct.mk (ofAdd (0 : IwasawaAlgebraTwo p)) (xBar p)⁻¹ :
      MagnusSemidirectOne p) := by
    refine inv_eq_iff_mul_eq_one.mpr (SemidirectProduct.ext ?_ (mul_inv_cancel _))
    simp
  rw [commU_def, commElem_def, map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy,
    hyinv, hxinv, mul_assoc (_ * _) (SemidirectProduct.mk (ofAdd 1) (yBar p)), hyx]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, leftMulMulAut_apply,
      toAdd_ofAdd, mul_zero, add_zero, ← ofAdd_add]
    congr 1
    apply (iwasawaTwoMvPowerSeriesEquiv p).injective
    rw [mul_one, mul_inv_rev, inv_inv, inv_inv, map_mul, magnusDetectorConst]
    simp only [map_add, map_neg, map_mul, map_sub, map_one]
    ring
  · simp only [SemidirectProduct.mul_right]
    rw [hcomm_xy]
    group

lemma magnusLiftOne_mem_range_inl_of_mem_derived {d : freeProPTwo p}
    (hd : d ∈ derivedSubgroup p) : (magnusLiftOne p d).right = 1 := by
  let rHom : MagnusSemidirectOne p →ₜ* AbelianQuot p :=
    { toMonoidHom := SemidirectProduct.rightHom
      continuous_toFun := continuous_magnusRight p }
  have hle : derivedSubgroup p ≤ (rHom.comp (magnusLiftOne p)).ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage ((continuous_magnusRight p).comp (magnusLiftOne p).continuous))
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker]
    change (magnusLiftOne p ⁅a, b⁆).right = 1
    rw [map_commutatorElement, commutatorElement_def,
      SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
      SemidirectProduct.inv_right, SemidirectProduct.inv_right,
      magnusLiftOne_right, magnusLiftOne_right]
    have hcomm : (a : AbelianQuot p) * (b : AbelianQuot p) =
        (b : AbelianQuot p) * (a : AbelianQuot p) :=
      (abelianQuotTopEquiv p).injective (by simp [mul_comm])
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
  exact hle hd

lemma magnusLiftOne_eq_one_of_mem_secondDerived {d : freeProPTwo p}
    (hd : d ∈ secondDerivedSubgroup p) : magnusLiftOne p d = 1 := by
  have hle : secondDerivedSubgroup p ≤ (magnusLiftOne p).ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage (magnusLiftOne p).continuous)
    rw [Subgroup.commutator_le]
    intro a ha b hb
    rw [MonoidHom.mem_ker, map_commutatorElement]
    have ha1 := magnusLiftOne_mem_range_inl_of_mem_derived p ha
    have hb1 := magnusLiftOne_mem_range_inl_of_mem_derived p hb
    refine SemidirectProduct.ext ?_ ?_
    · simp [commutatorElement_def, ha1, hb1]
    · simp [commutatorElement_def, ha1, hb1]
  exact hle hd

/-- `R`-linear map `M₁ = D / D₂ →ₗ[R] R` induced by `magnusLiftOne` on `D`. -/
noncomputable def magnusQuotMap :
    Additive (QuotientD1D2 p) →ₗ[IwasawaAlgebraTwo p] IwasawaAlgebraTwo p :=
  let fMul : QuotientD1D2 p →* Multiplicative (IwasawaAlgebraTwo p) :=
    QuotientGroup.lift ((secondDerivedSubgroup p).subgroupOf (derivedSubgroup p))
      { toFun := fun d ↦ (magnusLiftOne p (d : freeProPTwo p)).left
        map_one' := by simp
        map_mul' := fun d₁ d₂ ↦ by
          have h1 := magnusLiftOne_mem_range_inl_of_mem_derived p d₁.2
          simp [map_mul, SemidirectProduct.mul_left, h1] }
      fun d hd ↦ by
        rw [MonoidHom.mem_ker]
        change (magnusLiftOne p (d : freeProPTwo p)).left = 1
        rw [magnusLiftOne_eq_one_of_mem_secondDerived p (Subgroup.mem_subgroupOf.mp hd)]
        rfl
  have hfMul_cont : Continuous fMul :=
    continuous_quot_lift _
      (((continuous_magnusLeft p).comp (magnusLiftOne p).continuous).comp continuous_subtype_val)
  { toFun := fun m ↦ toAdd (fMul (toMul m))
    map_add' := fun m₁ m₂ ↦ by simp [map_mul]
    map_smul' := fun r m ↦ by
      have hG : ∀ g : AbelianQuot p, ∀ x : QuotientD1D2 p,
          toAdd (fMul (g • x)) =
            completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g * toAdd (fMul x) := by
        intro g x
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
        obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective x
        change toAdd (magnusLiftOne p (f⁻¹ * (d : freeProPTwo p) * f)).left =
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f : AbelianQuot p) *
            toAdd (magnusLiftOne p (d : freeProPTwo p)).left
        have hd1 := magnusLiftOne_mem_range_inl_of_mem_derived p d.2
        have hstep : toAdd (magnusLiftOne p (f⁻¹ * (d : freeProPTwo p) * f)).left =
            toAdd (((leftMulMulAut p (f : AbelianQuot p)⁻¹) (magnusLiftOne p f).left)⁻¹ *
              ((leftMulMulAut p (f : AbelianQuot p)⁻¹)
                (magnusLiftOne p (d : freeProPTwo p)).left) *
              ((leftMulMulAut p (f : AbelianQuot p)⁻¹) (magnusLiftOne p f).left)) := by
          simp only [map_mul, map_inv, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
            SemidirectProduct.inv_right, SemidirectProduct.mul_right,
            hd1, mul_one, magnusLiftOne_right]
        have hconj_add : ∀ a b : Multiplicative (IwasawaAlgebraTwo p),
            toAdd (a⁻¹ * b * a) = toAdd b := by
          intro a b
          have ha : toAdd (a⁻¹) = -toAdd a := rfl
          change toAdd (a⁻¹) + toAdd b + toAdd a = toAdd b
          rw [ha]; abel
        rw [hstep, hconj_add, leftMulMulAut_apply, toAdd_ofAdd, inv_inv]
      have hZp : ∀ (z : ℤ_[p]) (y : Additive (QuotientD1D2 p)),
          toAdd (fMul (toMul ((algebraMap ℤ_[p] (IwasawaAlgebraTwo p) z) • y))) =
            z • toAdd (fMul (toMul y)) := fun z y ↦ by
        let h1 : ℤ_[p] →+ IwasawaAlgebraTwo p :=
          { toFun := fun w ↦ toAdd (fMul (toMul ((algebraMap ℤ_[p] (IwasawaAlgebraTwo p) w) • y)))
            map_zero' := by simp
            map_add' := fun w₁ w₂ ↦ by simp [map_add, add_smul, map_mul] }
        let h2 : ℤ_[p] →+ IwasawaAlgebraTwo p :=
          { toFun := fun w ↦ w • toAdd (fMul (toMul y))
            map_zero' := by simp
            map_add' := fun w₁ w₂ ↦ by simp [add_smul] }
        have hc1 : Continuous h1 := by
          let _ := continuousSMul_moduleQuotientD1D2 p
          exact continuous_toAdd.comp (hfMul_cont.comp (continuous_ofMul.comp
            ((continuous_algebraMap ℤ_[p] (IwasawaAlgebraTwo p)).smul continuous_const)))
        have hc2 : Continuous h2 := continuous_id.smul continuous_const
        have hsub : ((AddSubmonoid.closure (Set.range (Nat.cast : ℕ → ℤ_[p]))) : Set ℤ_[p]) ⊆
            {w | h1 w = h2 w} := by
          intro w hw
          induction hw using AddSubmonoid.closure_induction with
          | mem _ hn =>
            obtain ⟨n, rfl⟩ := hn
            simp [h1, h2, map_natCast, Nat.cast_smul_eq_nsmul, map_pow]
          | zero => simp
          | add _ _ _ _ ih1 ih2 =>
            rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, ih1, ih2, map_add]
        have hdense :
            Dense ((AddSubmonoid.closure (Set.range (Nat.cast : ℕ → ℤ_[p]))) : Set ℤ_[p]) :=
          (PadicInt.denseRange_natCast (p := p)).mono AddSubmonoid.subset_closure
        have heq : h1 z = h2 z := by
          change z ∈ {w | h1 w = h2 w}
          rw [← (isClosed_eq hc1 hc2).closure_eq]
          exact closure_mono hsub (hdense.closure_eq ▸ Set.mem_univ z)
        exact heq
      let φ₁ : IwasawaAlgebraTwo p →ₗ[ℤ_[p]] IwasawaAlgebraTwo p :=
        { toFun := fun s ↦ toAdd (fMul (toMul (s • m)))
          map_add' := fun s₁ s₂ ↦ by simp [add_smul, map_mul]
          map_smul' := fun c s ↦ by
            rw [RingHom.id_apply, Algebra.smul_def, mul_smul]
            exact hZp c (s • m) }
      let φ₂ : IwasawaAlgebraTwo p →ₗ[ℤ_[p]] IwasawaAlgebraTwo p :=
        LinearMap.mulRight ℤ_[p] (toAdd (fMul (toMul m)))
      have hc₁ : Continuous φ₁ := continuous_toAdd.comp
        (hfMul_cont.comp (continuous_ofMul.comp
          ((continuousSMul_moduleQuotientD1D2 p).continuous_smul.comp
            (continuous_id.prodMk continuous_const))))
      have hc₂ : Continuous φ₂ := continuous_id.mul continuous_const
      have hagree : ∀ g : AbelianQuot p,
          φ₁ (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) =
            φ₂ (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) := fun g ↦ by
        change toAdd (fMul (toMul (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g • m))) =
          completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g * toAdd (fMul (toMul m))
        rw [moduleQuotientD1D2_of_smul]
        exact hG g (toMul m)
      have hall : ∀ s : IwasawaAlgebraTwo p, φ₁ s = φ₂ s := by
        intro s
        have hsub : ((Submodule.span ℤ_[p]
            (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
              Set (IwasawaAlgebraTwo p)) ⊆ {y | φ₁ y = φ₂ y} := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem _ hg => obtain ⟨g, rfl⟩ := hg; exact hagree g
          | zero => simp
          | add _ _ _ _ ih1 ih2 =>
            rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢; rw [map_add, ih1, ih2, map_add]
          | smul c _ _ ih => rw [Set.mem_ofPred_eq] at ih ⊢; rw [map_smul, ih, map_smul]
        change s ∈ {y | φ₁ y = φ₂ y}
        rw [← (isClosed_eq hc₁ hc₂).closure_eq]
        exact closure_mono hsub
          ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
            Set.mem_univ s)
      simpa [φ₁, φ₂] using hall r }

/-- **Proposition `\ref{P1}`(i)**: `M₁ = Additive (QuotientD1D2 p)` is the free cyclic
`IwasawaAlgebraTwo p`-module generated by `uBar p`, yielding an `IwasawaAlgebraTwo p`-linear
isomorphism `IwasawaAlgebraTwo p ≃ₗ[IwasawaAlgebraTwo p] Additive (QuotientD1D2 p)`. -/
noncomputable def freeCyclicActionEquiv :
    IwasawaAlgebraTwo p ≃ₗ[IwasawaAlgebraTwo p] Additive (QuotientD1D2 p) :=
  let φ : IwasawaAlgebraTwo p →ₗ[IwasawaAlgebraTwo p] Additive (QuotientD1D2 p) :=
    { toFun := fun r ↦ r • uBar p
      map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ (uBar p)
      map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ (uBar p) }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun r hr ↦ ?_
    have hdet := congrArg (magnusQuotMap p) hr
    change magnusQuotMap p (r • uBar p) = magnusQuotMap p 0 at hdet
    rw [map_smul, map_zero, smul_eq_mul] at hdet
    have hu_det : magnusQuotMap p (uBar p) = magnusDetectorConst p := by
      change toAdd (magnusLiftOne p (commU p)).left = magnusDetectorConst p
      rw [magnusLiftOne_commU]; rfl
    rw [hu_det] at hdet
    let Φ := iwasawaTwoMvPowerSeriesEquiv p
    have hΦ := congrArg Φ hdet
    rw [map_mul, map_zero] at hΦ
    rcases mul_eq_zero.mp hΦ with hr0 | hc0
    · exact Φ.injective (hr0.trans (map_zero Φ).symm)
    · exact absurd (Φ.injective (hc0.trans (map_zero Φ).symm)) (magnusDetectorConst_ne_zero p)
  have hsurj : Function.Surjective φ := by
    let _ := continuousSMul_moduleQuotientD1D2 p
    have hrange_closed : IsClosed (φ.range : Set (Additive (QuotientD1D2 p))) :=
      (isCompact_range (continuous_id.smul continuous_const)).isClosed
    let qMap : derivedSubgroup p → Additive (QuotientD1D2 p) :=
      fun d ↦ Additive.ofMul (QuotientGroup.mk d)
    have hqMap_cont : Continuous qMap :=
      continuous_ofMul.comp QuotientGroup.continuous_mk
    let Hsub : Subgroup (derivedSubgroup p) :=
      { carrier := qMap ⁻¹' (φ.range : Set (Additive (QuotientD1D2 p)))
        one_mem' := by simp [qMap]
        mul_mem' := fun {a b} ha hb ↦ by
          change qMap (a * b) ∈ φ.range
          have hq : qMap (a * b) = qMap a + qMap b := by simp [qMap]
          rw [hq]; exact φ.range.add_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change qMap a⁻¹ ∈ φ.range
          have hq : qMap a⁻¹ = -qMap a := by simp [qMap]
          rw [hq]; exact φ.range.neg_mem ha }
    let HF : Subgroup (freeProPTwo p) := Hsub.map (derivedSubgroup p).subtype
    have hHF_closed : IsClosed (HF : Set (freeProPTwo p)) := by
      let _ : CompactSpace (derivedSubgroup p) :=
        isCompact_iff_compactSpace.mp (isClosed_derivedSubgroup p).isCompact
      have hHsub_compact : IsCompact (Hsub : Set (derivedSubgroup p)) :=
        (hrange_closed.preimage hqMap_cont).isCompact
      exact (hHsub_compact.image continuous_subtype_val).isClosed
    have hHF_norm : HF.Normal := by
      refine ⟨fun x hx f ↦ ?_⟩
      obtain ⟨d, hd, rfl⟩ := hx
      have hfd : f * (d : freeProPTwo p) * f⁻¹ ∈ derivedSubgroup p := by
        simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem d d.2 f
      refine ⟨⟨f * (d : freeProPTwo p) * f⁻¹, hfd⟩, ?_, rfl⟩
      obtain ⟨r, hr⟩ := hd
      refine ⟨completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f⁻¹ : AbelianQuot p) * r, ?_⟩
      have hφr : r • uBar p = qMap d := hr
      change (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (f⁻¹ : AbelianQuot p) * r) • uBar p =
        qMap ⟨f * (d : freeProPTwo p) * f⁻¹, hfd⟩
      rw [mul_smul, hφr, moduleQuotientD1D2_of_smul]
      apply Additive.toMul.injective
      have hfinv : (f⁻¹ : AbelianQuot p) = ((f⁻¹ : freeProPTwo p) : AbelianQuot p) := rfl
      change ((f⁻¹ : AbelianQuot p) • (QuotientGroup.mk d : QuotientD1D2 p)) =
        QuotientGroup.mk ⟨f * (d : freeProPTwo p) * f⁻¹, hfd⟩
      rw [hfinv, smul_quotientD1D2_mk]; apply QuotientGroup.eq.mpr
      change ((f⁻¹)⁻¹ * (d : freeProPTwo p) * f⁻¹)⁻¹ * (f * (d : freeProPTwo p) * f⁻¹) ∈
        secondDerivedSubgroup p
      have heq : ((f⁻¹)⁻¹ * (d : freeProPTwo p) * f⁻¹)⁻¹ * (f * (d : freeProPTwo p) * f⁻¹) = 1 := by
        group
      rw [heq]; exact (secondDerivedSubgroup p).one_mem
    have hu_mem : commU p ∈ HF := by
      refine ⟨⟨commU p, Subgroup.le_topologicalClosure _
        (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩,
        ⟨1, one_smul _ _⟩, rfl⟩
    have hD_le : derivedSubgroup p ≤ HF := by
      rw [derivedSubgroup_eq_topologicalClosure_normalClosure_commU p,
        Subgroup.topologicalClosure_normalClosure_le_iff hHF_closed, Set.singleton_subset_iff]
      exact hu_mem
    intro m
    obtain ⟨q, hq⟩ := Additive.ofMul.surjective m
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨d', hd', hdd'⟩ := hD_le d.2
    have heq : d' = d := Subtype.ext hdd'
    subst heq; rw [← hq]; exact hd'
  LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

@[simp]
theorem freeCyclicActionEquiv_apply (r : IwasawaAlgebraTwo p) :
    freeCyclicActionEquiv p r = r • uBar p := rfl

end FreeCyclicModule

end Papers.arxiv_2505_04816

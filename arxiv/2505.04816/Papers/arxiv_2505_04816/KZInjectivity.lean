module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Segal, "On some relatively free pro-p
   groups", arXiv:2505.04816, https://arxiv.org/abs/2505.04816. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04816.KZEmbedding
public import TauCeti.Topology.Algebra.Group.Profinite.Free.LowerCentralSeries
public import TauCeti.Topology.Algebra.Group.Profinite.Free.OpenSubgroup

import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Continuous

/-!
# Injectivity of the Embedding $\Theta : M_2 \to S$ (Proposition `\ref{KZprop}`)

This module proves the injectivity of $\Theta : M_2 = D_2/D_3 \to S = \mathbb{Z}_p[[X \times X]]$
in Proposition `\ref{KZprop}` of Dan Segal's *On some relatively free pro-$p$ groups*
(`arXiv:2505.04816`, Subsection 3.1 `\label{Mnstruct}`) using the filtration by finite-index
open normal subgroups $U_N \le F$ containing $D$ and the exterior-square description of
$\mathrm{gr}_1(U_N)$ for finitely generated free pro-$p$ groups.

## Main declarations

* `Papers.arxiv_2505_04816.kzTheta_injective`: injectivity of `kzTheta p`.

## Source correspondence

* `main.tex` (`arXiv:2505.04816`, Proposition `\ref{KZprop}`,
  lines 530–553): `kzTheta_injective`.

## Formalization Notes

None.
-/

public section

open TauCeti Multiplicative Additive
open scoped MvPowerSeries.WithPiTopology commutatorElement

namespace Papers.arxiv_2505_04816

section KZInjectivity

attribute [local instance] moduleQuotientD1D2 moduleQuotientD2D3

variable (p : ℕ) [Fact p.Prime]

private instance : T2Space (AbelianQuot p) :=
  Homeomorph.t2Space (abelianQuotTopEquiv p).symm.toHomeomorph

private noncomputable instance instModulePadicInt_quotientD1D2 :
    Module ℤ_[p] (Additive (QuotientD1D2 p)) :=
  (isProP_quotientD1D2 p).module

private instance instIsScalarTower_quotientD1D2 :
    IsScalarTower ℤ_[p] (IwasawaAlgebraTwo p) (Additive (QuotientD1D2 p)) :=
  (isProP_quotientD1D2 p).isScalarTower_completedGroupAlgebraModule (AbelianQuot p)

/-! ### 1. Open Normal Filtration $U_N \le F$ Above $D$ -/

private noncomputable def modPowChar (N : ℕ) :
    freeProPTwo p →ₜ* Multiplicative (Fin 2 → ZMod (p ^ (N + 1))) where
  toMonoidHom :=
    { toFun := fun f ↦ ofAdd fun i : Fin 2 ↦
        PadicInt.toZModPow (N + 1) ((freeProP.exponentSum p (Fin 2) f).toAdd i)
      map_one' := by ext i; simp
      map_mul' := fun f₁ f₂ ↦ by ext i; simp }
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun i ↦
    (PadicInt.continuous_toZModPow (N + 1)).comp
      ((continuous_apply i).comp
        (continuous_toAdd.comp (freeProP.exponentSum p (Fin 2)).continuous)))

private noncomputable def unSubgroup (N : ℕ) : OpenNormalSubgroup (freeProPTwo p) where
  toSubgroup := (modPowChar p N).ker
  isOpen' := by
    have _ : DiscreteTopology (Multiplicative (Fin 2 → ZMod (p ^ (N + 1)))) :=
      Finite.instDiscreteTopology
    exact (isOpen_discrete {1}).preimage (modPowChar p N).continuous

private lemma derivedSubgroup_le_unSubgroup (N : ℕ) :
    derivedSubgroup p ≤ (unSubgroup p N).toSubgroup := by
  refine Subgroup.topologicalClosure_minimal _ ?_ (unSubgroup p N).isClosed
  rw [Subgroup.commutator_le]
  intro a _ b _
  change ⁅a, b⁆ ∈ (modPowChar p N).ker
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

private lemma unSubgroup_antitone : Antitone (unSubgroup p) := by
  intro M N hMN f hf
  have hkerN : f ∈ (modPowChar p N).ker := hf
  change f ∈ (modPowChar p M).ker
  rw [MonoidHom.mem_ker] at hkerN ⊢
  ext i
  have hi := congrFun (congrArg Multiplicative.toAdd hkerN) i
  simp only [modPowChar, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, toAdd_one, Pi.zero_apply] at hi ⊢
  have hcast := RingHom.congr_fun
    (PadicInt.zmod_cast_comp_toZModPow (M + 1) (N + 1) (Nat.add_le_add_right hMN 1))
    ((freeProP.exponentSum p (Fin 2) f).toAdd i)
  rw [← hcast, RingHom.comp_apply, hi, map_zero]

private lemma iInf_unSubgroup :
    (⨅ N : ℕ, (unSubgroup p N).toSubgroup) = derivedSubgroup p := by
  refine le_antisymm ?_ (le_iInf (derivedSubgroup_le_unSubgroup p))
  intro f hf
  rw [Subgroup.mem_iInf] at hf
  change f ∈ (commutator (freeProPTwo p)).topologicalClosure
  rw [← freeProP.exponentSum_eq_one_iff]
  apply Multiplicative.toAdd.injective
  funext i
  rw [toAdd_one, Pi.zero_apply]
  refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
  rw [map_zero]
  cases k with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ N =>
    have hN : f ∈ (modPowChar p N).ker := hf N
    rw [MonoidHom.mem_ker] at hN
    simpa [modPowChar] using congrFun (congrArg Multiplicative.toAdd hN) i

private noncomputable def un1 (N : ℕ) : Subgroup (freeProPTwo p) :=
  Subgroup.topologicalClosure (⁅(unSubgroup p N).toSubgroup, (unSubgroup p N).toSubgroup⁆)

private noncomputable def un2 (N : ℕ) : Subgroup (freeProPTwo p) :=
  Subgroup.topologicalClosure (⁅un1 p N, (unSubgroup p N).toSubgroup⁆)

private lemma secondDerivedSubgroup_le_un1 (N : ℕ) : secondDerivedSubgroup p ≤ un1 p N :=
  Subgroup.topologicalClosure_minimal _
    ((Subgroup.commutator_mono (derivedSubgroup_le_unSubgroup p N)
      (derivedSubgroup_le_unSubgroup p N)).trans (Subgroup.le_topologicalClosure _))
    (Subgroup.isClosed_topologicalClosure _)

omit [Fact (Nat.Prime p)] in
private lemma map_pLowerCentralSeries_one {U : Subgroup (freeProPTwo p)}
    (hU : IsClosed (U : Set (freeProPTwo p))) :
    (pLowerCentralSeries 0 U 1).map U.subtype = ⁅U, U⁆.topologicalClosure := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  rw [← closedLowerCentralSeries_def U 1, closedLowerCentralSeries_one,
    MonoidHom.map_topologicalClosure U.subtype continuous_subtype_val _
      (Subgroup.isClosed_topologicalClosure _).isCompact,
    _root_.commutator_def U, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]

omit [Fact (Nat.Prime p)] in
private lemma map_pLowerCentralSeries_two {U : Subgroup (freeProPTwo p)}
    (hU : IsClosed (U : Set (freeProPTwo p))) :
    (pLowerCentralSeries 0 U 2).map U.subtype =
      ⁅⁅U, U⁆.topologicalClosure, U⁆.topologicalClosure := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  rw [← closedLowerCentralSeries_def U 2, closedLowerCentralSeries_succ U 1,
    MonoidHom.map_topologicalClosure U.subtype continuous_subtype_val _
      (Subgroup.isClosed_topologicalClosure _).isCompact,
    Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype,
    closedLowerCentralSeries_def U 1, map_pLowerCentralSeries_one p hU]

private lemma mem_pLowerCentralSeries_one_of_un1 (N : ℕ) {d : freeProPTwo p}
    (hd : d ∈ secondDerivedSubgroup p) :
    (⟨d, derivedSubgroup_le_unSubgroup p N (secondDerivedSubgroup_le_derivedSubgroup p hd)⟩ :
      (unSubgroup p N).toSubgroup) ∈ pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 1 := by
  have hmem : d ∈ un1 p N := secondDerivedSubgroup_le_un1 p N hd
  have hcl : (pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 1).map
      (unSubgroup p N).toSubgroup.subtype = un1 p N :=
    map_pLowerCentralSeries_one p (unSubgroup p N).isClosed
  obtain ⟨y, hy1, hy2⟩ := Subgroup.mem_map.mp (hcl.symm ▸ hmem)
  have hy_eq : y = ⟨d, derivedSubgroup_le_unSubgroup p N
      (secondDerivedSubgroup_le_derivedSubgroup p hd)⟩ := Subtype.ext hy2
  exact hy_eq ▸ hy1

/-! ### 2. Level-$N$ Comparison Homomorphism $\beta_N : S \to \mathrm{gr}_1(U_N)$ -/

private instance instCompactSpace_unSubgroup (N : ℕ) :
    CompactSpace (unSubgroup p N).toSubgroup :=
  isCompact_iff_compactSpace.mp (unSubgroup p N).isClosed.isCompact

private lemma isProP_unSubgroup (N : ℕ) : IsProP p (unSubgroup p N).toSubgroup :=
  (isProP_freeProP p (Fin 2)).subgroup (unSubgroup p N).toSubgroup

private noncomputable instance instModulePadicInt_lcs (N k : ℕ) :
    Module ℤ_[p] (lcsGradedPiece (unSubgroup p N).toSubgroup k) :=
  (isProP_unSubgroup p N).gradedPieceModule 0 k

private lemma continuousSMul_lcsGradedPiece (N k : ℕ) :
    let _ := (isProP_unSubgroup p N).gradedPieceModule 0 k
    ContinuousSMul ℤ_[p] (lcsGradedPiece (unSubgroup p N).toSubgroup k) := by
  rw [IsProP.gradedPieceModule_def]
  exact (((isProP_unSubgroup p N).subgroup _).quotient _).continuousSMul_module

private instance instT2Space_lcs (N k : ℕ) :
    T2Space (lcsGradedPiece (unSubgroup p N).toSubgroup k) := by
  have : IsClosed (((pLowerCentralSeries 0 (unSubgroup p N).toSubgroup (k + 1)).subgroupOf
      (pLowerCentralSeries 0 (unSubgroup p N).toSubgroup k) :
      Subgroup (pLowerCentralSeries 0 (unSubgroup p N).toSubgroup k)) :
      Set (pLowerCentralSeries 0 (unSubgroup p N).toSubgroup k)) :=
    (isClosed_pLowerCentralSeries (k + 1)).preimage continuous_subtype_val
  exact inferInstance

private noncomputable def vnAb (N : ℕ) : OpenNormalSubgroup (AbelianQuot p) where
  toSubgroup := (unSubgroup p N).toSubgroup.map (QuotientGroup.mk' (derivedSubgroup p))
  isOpen' := QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ (unSubgroup p N).isOpen

private noncomputable def vnProd (N : ℕ) : OpenNormalSubgroup (AbelianQuot p × AbelianQuot p) where
  toSubgroup := (vnAb p N).toSubgroup.prod (vnAb p N).toSubgroup
  isOpen' := (vnAb p N).isOpen.prod (vnAb p N).isOpen

private noncomputable instance instFintype_vnAb (N : ℕ) :
    Fintype (AbelianQuot p ⧸ (vnAb p N).toSubgroup) :=
  have _ : Finite (AbelianQuot p ⧸ (vnAb p N).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (vnAb p N).isOpen
  Fintype.ofFinite _

private noncomputable instance instFintype_vnProd (N : ℕ) :
    Fintype ((AbelianQuot p × AbelianQuot p) ⧸ (vnProd p N).toSubgroup) :=
  have _ : Finite ((AbelianQuot p × AbelianQuot p) ⧸ (vnProd p N).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (vnProd p N).isOpen
  Fintype.ofFinite _

private noncomputable def jMul (N : ℕ) :
    QuotientD1D2 p →* Multiplicative (lcsGradedPiece (unSubgroup p N).toSubgroup 0) :=
  QuotientGroup.lift ((secondDerivedSubgroup p).subgroupOf (derivedSubgroup p))
    { toFun := fun d ↦ Multiplicative.ofAdd
        (gradedMkZero 0 (unSubgroup p N).toSubgroup
          ⟨d.1, derivedSubgroup_le_unSubgroup p N d.2⟩)
      map_one' := by
        change Multiplicative.ofAdd (gradedMkZero 0 (unSubgroup p N).toSubgroup 1) = 1
        rw [gradedMkZero_one]; rfl
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd (gradedMkZero 0 (unSubgroup p N).toSubgroup
          (⟨a.1, derivedSubgroup_le_unSubgroup p N a.2⟩ *
            ⟨b.1, derivedSubgroup_le_unSubgroup p N b.2⟩)) = _
        rw [gradedMkZero_mul]; rfl }
    fun d hd ↦ by
      change Multiplicative.ofAdd (gradedMkZero 0 (unSubgroup p N).toSubgroup
        ⟨d.1, derivedSubgroup_le_unSubgroup p N d.2⟩) = 1
      rw [← ofAdd_zero]
      congr 1
      rw [gradedMkZero_eq_zero_iff]
      exact mem_pLowerCentralSeries_one_of_un1 p N (Subgroup.mem_subgroupOf.mp hd)

private lemma continuous_jMul (N : ℕ) : Continuous (jMul p N) :=
  continuous_quot_lift _
    (continuous_ofAdd.comp
      ((continuous_gradedMkZero (p := 0) (G := (unSubgroup p N).toSubgroup)).comp
        (continuous_subtype_val.subtype_mk _)))

private noncomputable def jLin (N : ℕ) :
    Additive (QuotientD1D2 p) →ₗ[ℤ_[p]] lcsGradedPiece (unSubgroup p N).toSubgroup 0 where
  toFun x := Multiplicative.toAdd (jMul p N (toMul x))
  map_add' x y := by
    change Multiplicative.toAdd (jMul p N (toMul x * toMul y)) = _
    rw [map_mul, toAdd_mul]
  map_smul' c x := by
    rw [RingHom.id_apply]
    let _ := (isProP_quotientD1D2 p).continuousSMul_module
    let _ := continuousSMul_lcsGradedPiece p N 0
    let h1 : ℤ_[p] → lcsGradedPiece (unSubgroup p N).toSubgroup 0 :=
      fun w ↦ Multiplicative.toAdd (jMul p N (toMul (w • x)))
    let h2 : ℤ_[p] → lcsGradedPiece (unSubgroup p N).toSubgroup 0 :=
      fun w ↦ w • Multiplicative.toAdd (jMul p N (toMul x))
    have hc1 : Continuous h1 :=
      continuous_toAdd.comp ((continuous_jMul p N).comp
        (continuous_toMul.comp (continuous_id.smul continuous_const)))
    have hc2 : Continuous h2 := continuous_id.smul continuous_const
    have hZ : h1 ∘ (Int.cast : ℤ → ℤ_[p]) = h2 ∘ (Int.cast : ℤ → ℤ_[p]) := by
      funext n
      change Multiplicative.toAdd (jMul p N (toMul ((n : ℤ_[p]) • x))) =
        (n : ℤ_[p]) • Multiplicative.toAdd (jMul p N (toMul x))
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, toMul_zsmul, map_zpow, toAdd_zpow]
    exact congrFun (PadicInt.denseRange_intCast.equalizer hc1 hc2 hZ) c

private lemma continuous_jLin (N : ℕ) : Continuous (jLin p N) :=
  continuous_toAdd.comp ((continuous_jMul p N).comp continuous_toMul)

private lemma jLin_freeCyclic_inv (N : ℕ) (g : AbelianQuot p)
    {v : AbelianQuot p} (hv : v ∈ (vnAb p N).toSubgroup) :
    jLin p N (freeCyclicActionEquiv p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) (g * v))) =
      jLin p N (freeCyclicActionEquiv p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) := by
  obtain ⟨u_f, hu_f, hv_eq⟩ := hv
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
  have hu_ab : v = (u_f : AbelianQuot p) := hv_eq.symm
  rw [freeCyclicActionEquiv_apply, freeCyclicActionEquiv_apply, hu_ab, ← QuotientGroup.mk_mul,
    moduleQuotientD1D2_of_smul, moduleQuotientD1D2_of_smul]
  have hcuD : commU p ∈ derivedSubgroup p :=
    Subgroup.le_topologicalClosure _
      (commElem_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hfuD : (f * u_f)⁻¹ * commU p * (f * u_f) ∈ derivedSubgroup p := by
    simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem (commU p) hcuD (f * u_f)⁻¹
  have hfD : f⁻¹ * commU p * f ∈ derivedSubgroup p := by
    simpa [mul_assoc] using (instNormal_derivedSubgroup p).conj_mem (commU p) hcuD f⁻¹
  change gradedMkZero 0 (unSubgroup p N).toSubgroup
      ⟨(f * u_f)⁻¹ * commU p * (f * u_f), derivedSubgroup_le_unSubgroup p N hfuD⟩ =
    gradedMkZero 0 (unSubgroup p N).toSubgroup
      ⟨f⁻¹ * commU p * f, derivedSubgroup_le_unSubgroup p N hfD⟩
  rw [← sub_eq_zero, sub_eq_add_neg, ← gradedMkZero_inv, ← gradedMkZero_mul,
    gradedMkZero_eq_zero_iff]
  let a : (unSubgroup p N).toSubgroup := ⟨f⁻¹ * commU p * f, derivedSubgroup_le_unSubgroup p N hfD⟩
  let b : (unSubgroup p N).toSubgroup := ⟨u_f, hu_f⟩
  have hcomm_mem : ⁅b⁻¹, a⁆ ∈ pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 1 :=
    commutator_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero 0 _)
      (mem_pLowerCentralSeries_zero 0 _)
  have heq_el : (⟨(f * u_f)⁻¹ * commU p * (f * u_f),
      derivedSubgroup_le_unSubgroup p N hfuD⟩ : (unSubgroup p N).toSubgroup) *
      (⟨f⁻¹ * commU p * f, derivedSubgroup_le_unSubgroup p N hfD⟩ :
        (unSubgroup p N).toSubgroup)⁻¹ = ⁅b⁻¹, a⁆ := by
    apply Subtype.ext
    dsimp only [a, b]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
    group
  rwa [heq_el]

private noncomputable def jQ (N : ℕ) :
    (AbelianQuot p ⧸ (vnAb p N).toSubgroup) → lcsGradedPiece (unSubgroup p N).toSubgroup 0 :=
  Quotient.lift (fun g : AbelianQuot p ↦
    jLin p N (freeCyclicActionEquiv p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)))
    fun g₁ g₂ hrel ↦ by
      have hv : g₁⁻¹ * g₂ ∈ (vnAb p N).toSubgroup := QuotientGroup.leftRel_apply.mp hrel
      have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by simp
      rw [hg₂]; exact (jLin_freeCyclic_inv p N g₁ hv).symm

private lemma jQ_mk (N : ℕ) (g : AbelianQuot p) :
    jQ p N (QuotientGroup.mk g) =
      jLin p N (freeCyclicActionEquiv p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g)) := rfl

private noncomputable def jSum (N : ℕ) :
    IwasawaAlgebraTwo p →ₗ[ℤ_[p]] lcsGradedPiece (unSubgroup p N).toSubgroup 0 :=
  ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
    { toFun := fun r ↦
        ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) r).coeff q) • jQ p N q
      map_add' := fun r₁ r₂ ↦ by simp [map_add, add_smul]
      map_smul' := fun c r ↦ by simp [map_smul, mul_smul] }

private lemma jSum_apply (N : ℕ) (r : IwasawaAlgebraTwo p) :
    jSum p N r = ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
      ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) r).coeff q) • jQ p N q := by
  simp only [jSum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

private lemma continuous_jSum (N : ℕ) : Continuous (jSum p N) := by
  let _ := continuousSMul_lcsGradedPiece p N 0
  have heq : ⇑(jSum p N) = fun r : IwasawaAlgebraTwo p ↦
      ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
        ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) r).coeff q) • jQ p N q :=
    funext (jSum_apply p N)
  rw [heq]
  refine continuous_finsetSum _ fun q _ ↦ ?_
  exact (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (AbelianQuot p) (vnAb p N) q).smul
    continuous_const

private lemma jSum_of (N : ℕ) (g : AbelianQuot p) :
    jSum p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g) =
      jQ p N (QuotientGroup.mk g) := by
  rw [jSum_apply, completedGroupAlgebra.proj_of]
  refine (Finset.sum_eq_single (QuotientGroup.mk g) ?_ ?_).trans ?_
  · intro q _ hq
    change (Finsupp.single (QuotientGroup.mk g) (1 : ℤ_[p]) q) • jQ p N q = 0
    rw [Finsupp.single_eq_of_ne hq, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · change (Finsupp.single (QuotientGroup.mk g) (1 : ℤ_[p]) (QuotientGroup.mk g)) •
      jQ p N (QuotientGroup.mk g) = _
    rw [Finsupp.single_eq_same, one_smul]

private lemma jSum_eq_jLin (N : ℕ) (r : IwasawaAlgebraTwo p) :
    jSum p N r = jLin p N (freeCyclicActionEquiv p r) := by
  let _ := continuousSMul_moduleQuotientD1D2 p
  have hc_rhs : Continuous fun x : IwasawaAlgebraTwo p ↦
      jLin p N (freeCyclicActionEquiv p x) := by
    refine (continuous_jLin p N).comp ?_
    have heq : ⇑(freeCyclicActionEquiv p) = fun x : IwasawaAlgebraTwo p ↦ x • uBar p :=
      funext (freeCyclicActionEquiv_apply p)
    rw [heq]
    exact continuous_id.smul continuous_const
  have hsub : ((Submodule.span ℤ_[p]
      (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
        Set (IwasawaAlgebraTwo p)) ⊆
      {x | jSum p N x = jLin p N (freeCyclicActionEquiv p x)} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨g, rfl⟩ := hg
      rw [Set.mem_ofPred_eq, jSum_of, jQ_mk]
    | zero => simp
    | add _ _ _ _ ih1 ih2 =>
      rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢
      rw [map_add, map_add, map_add, ih1, ih2]
    | smul c y _ ih =>
      rw [Set.mem_ofPred_eq] at ih ⊢
      have hfc : freeCyclicActionEquiv p (c • y) = c • freeCyclicActionEquiv p y := by
        rw [freeCyclicActionEquiv_apply, freeCyclicActionEquiv_apply, smul_assoc]
      rw [map_smul, hfc, map_smul, ih]
  change r ∈ {x | jSum p N x = jLin p N (freeCyclicActionEquiv p x)}
  rw [← (isClosed_eq (continuous_jSum p N) hc_rhs).closure_eq]
  exact closure_mono hsub
    ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
      Set.mem_univ r)

private noncomputable def eQProd (N : ℕ) :
    ((AbelianQuot p × AbelianQuot p) ⧸ (vnProd p N).toSubgroup) ≃*
      (AbelianQuot p ⧸ (vnAb p N).toSubgroup) × (AbelianQuot p ⧸ (vnAb p N).toSubgroup) :=
  let qProd : AbelianQuot p × AbelianQuot p →*
      (AbelianQuot p ⧸ (vnAb p N).toSubgroup) × (AbelianQuot p ⧸ (vnAb p N).toSubgroup) :=
    (QuotientGroup.mk' (vnAb p N).toSubgroup).prodMap (QuotientGroup.mk' (vnAb p N).toSubgroup)
  have hker : qProd.ker = (vnProd p N).toSubgroup := by
    ext ⟨g₁, g₂⟩
    simp [qProd, vnProd, QuotientGroup.eq_one_iff, Subgroup.mem_prod]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective qProd
      ((QuotientGroup.mk'_surjective _).prodMap (QuotientGroup.mk'_surjective _)))

@[simp]
private lemma eQProd_mk (N : ℕ) (g₁ g₂ : AbelianQuot p) :
    eQProd p N (QuotientGroup.mk (g₁, g₂)) = (QuotientGroup.mk g₁, QuotientGroup.mk g₂) := rfl

private noncomputable def unBracket (N : ℕ) :
    lcsGradedPiece (unSubgroup p N).toSubgroup 0 →+
      lcsGradedPiece (unSubgroup p N).toSubgroup 0 →+
        lcsGradedPiece (unSubgroup p N).toSubgroup 1 :=
  lcsBracket (unSubgroup p N).toSubgroup 0 0

private lemma unBracket_smul_left (N : ℕ) (c : ℤ_[p])
    (x y : lcsGradedPiece (unSubgroup p N).toSubgroup 0) :
    unBracket p N (c • x) y = c • unBracket p N x y := by
  let _ : ∀ k, Module ℤ_[p] (lcsGradedPiece (unSubgroup p N).toSubgroup k) :=
    fun k ↦ (isProP_unSubgroup p N).gradedPieceModule 0 k
  exact (isProP_unSubgroup p N).gradedBracket_smul_left c x y

private lemma unBracket_smul_right (N : ℕ) (c : ℤ_[p])
    (x y : lcsGradedPiece (unSubgroup p N).toSubgroup 0) :
    unBracket p N x (c • y) = c • unBracket p N x y := by
  let _ : ∀ k, Module ℤ_[p] (lcsGradedPiece (unSubgroup p N).toSubgroup k) :=
    fun k ↦ (isProP_unSubgroup p N).gradedPieceModule 0 k
  exact (isProP_unSubgroup p N).gradedBracket_smul_right c x y

private lemma unBracket_swap (N : ℕ) (x y : lcsGradedPiece (unSubgroup p N).toSubgroup 0) :
    unBracket p N y x = -unBracket p N x y := by
  change lcsBracket (unSubgroup p N).toSubgroup 0 0 y x =
    -lcsBracket (unSubgroup p N).toSubgroup 0 0 x y
  rw [← gradedCast_gradedBracket_swap, gradedCast_rfl]

private lemma unBracket_gradedMkZero (N : ℕ) (g h : (unSubgroup p N).toSubgroup) :
    unBracket p N (gradedMkZero 0 (unSubgroup p N).toSubgroup g)
        (gradedMkZero 0 (unSubgroup p N).toSubgroup h) =
      gradedMk 0 (unSubgroup p N).toSubgroup 1
        ⟨⁅g, h⁆, commutator_mem_pLowerCentralSeries
          (mem_pLowerCentralSeries_zero 0 g) (mem_pLowerCentralSeries_zero 0 h)⟩ :=
  gradedBracket_gradedMkZero g h

private noncomputable def betaN (N : ℕ) :
    DiagIwasawaTwo p →ₗ[ℤ_[p]] lcsGradedPiece (unSubgroup p N).toSubgroup 1 :=
  ∑ q : (AbelianQuot p × AbelianQuot p) ⧸ (vnProd p N).toSubgroup,
    { toFun := fun s ↦
        ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p)
          (vnProd p N) s).coeff q) •
          unBracket p N (jQ p N (eQProd p N q).1) (jQ p N (eQProd p N q).2)
      map_add' := fun s₁ s₂ ↦ by simp [map_add, add_smul]
      map_smul' := fun c s ↦ by simp [map_smul, mul_smul] }

private lemma betaN_apply (N : ℕ) (s : DiagIwasawaTwo p) :
    betaN p N s = ∑ q : (AbelianQuot p × AbelianQuot p) ⧸ (vnProd p N).toSubgroup,
      ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p)
        (vnProd p N) s).coeff q) •
        unBracket p N (jQ p N (eQProd p N q).1) (jQ p N (eQProd p N q).2) := by
  simp only [betaN, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

private lemma continuous_betaN (N : ℕ) : Continuous (betaN p N) := by
  let _ := continuousSMul_lcsGradedPiece p N 1
  have heq : ⇑(betaN p N) = fun s : DiagIwasawaTwo p ↦
      ∑ q : (AbelianQuot p × AbelianQuot p) ⧸ (vnProd p N).toSubgroup,
        ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p)
          (vnProd p N) s).coeff q) •
          unBracket p N (jQ p N (eQProd p N q).1) (jQ p N (eQProd p N q).2) :=
    funext (betaN_apply p N)
  rw [heq]
  refine continuous_finsetSum _ fun q _ ↦ ?_
  exact (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (AbelianQuot p × AbelianQuot p)
    (vnProd p N) q).smul continuous_const

private lemma betaN_of (N : ℕ) (g₁ g₂ : AbelianQuot p) :
    betaN p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂)) =
      unBracket p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂)) := by
  refine (betaN_apply p N _).trans ?_
  have hproj : completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p) (vnProd p N)
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂)) =
      MonoidAlgebra.single (QuotientGroup.mk (g₁, g₂)) (1 : ℤ_[p]) :=
    completedGroupAlgebra.proj_of ℤ_[p] (AbelianQuot p × AbelianQuot p) (vnProd p N) (g₁, g₂)
  refine (Finset.sum_eq_single (QuotientGroup.mk (g₁, g₂)) ?_ ?_).trans ?_
  · intro q _ hq
    have hcoeff : ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p)
        (vnProd p N) (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
          (g₁, g₂))).coeff q) = 0 := by
      rw [hproj]; exact Finsupp.single_eq_of_ne hq
    exact (congrArg (· • _) hcoeff).trans (zero_smul _ _)
  · intro h; exact absurd (Finset.mem_univ _) h
  · have hcoeff : ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p)
        (vnProd p N) (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p)
          (g₁, g₂))).coeff (QuotientGroup.mk (g₁, g₂))) = 1 := by
      rw [hproj]; exact Finsupp.single_eq_same
    calc
      ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p × AbelianQuot p) (vnProd p N)
          (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂))).coeff
            (QuotientGroup.mk (g₁, g₂))) •
          unBracket p N (jQ p N (eQProd p N (QuotientGroup.mk (g₁, g₂))).1)
            (jQ p N (eQProd p N (QuotientGroup.mk (g₁, g₂))).2)
        = (1 : ℤ_[p]) • unBracket p N
            (jQ p N (eQProd p N (QuotientGroup.mk (g₁, g₂))).1)
            (jQ p N (eQProd p N (QuotientGroup.mk (g₁, g₂))).2) := congrArg (· • _) hcoeff
      _ = unBracket p N (jQ p N (eQProd p N (QuotientGroup.mk (g₁, g₂))).1)
            (jQ p N (eQProd p N (QuotientGroup.mk (g₁, g₂))).2) := one_smul _ _
      _ = unBracket p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂)) := by
        have heq := eQProd_mk p N g₁ g₂
        exact congrArg₂ (fun u v ↦ unBracket p N (jQ p N u) (jQ p N v))
          (congrArg Prod.fst heq) (congrArg Prod.snd heq)

attribute [irreducible] jQ jSum unBracket betaN

private lemma leftEmbed_smul (c : ℤ_[p]) (x : IwasawaAlgebraTwo p) :
    leftEmbed p (c • x) = c • leftEmbed p x :=
  map_smul (completedGroupAlgebra.map ℤ_[p] (MonoidHom.inl (AbelianQuot p) (AbelianQuot p))
    (continuous_id.prodMk continuous_const)) c x

private lemma rightEmbed_smul (c : ℤ_[p]) (x : IwasawaAlgebraTwo p) :
    rightEmbed p (c • x) = c • rightEmbed p x :=
  map_smul (completedGroupAlgebra.map ℤ_[p] (MonoidHom.inr (AbelianQuot p) (AbelianQuot p))
    (continuous_const.prodMk continuous_id)) c x

private lemma unBracket_sum_left (N : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → lcsGradedPiece (unSubgroup p N).toSubgroup 0)
    (y : lcsGradedPiece (unSubgroup p N).toSubgroup 0) :
    unBracket p N (∑ i ∈ s, f i) y = ∑ i ∈ s, unBracket p N (f i) y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ _ => simp [Finset.sum_cons]

private noncomputable def betaN_lhs (N : ℕ) (a b : IwasawaAlgebraTwo p) :
    lcsGradedPiece (unSubgroup p N).toSubgroup 1 :=
  betaN p N (leftEmbed p a * rightEmbed p b - leftEmbed p b * rightEmbed p a)

private noncomputable def betaN_rhs (N : ℕ) (a b : IwasawaAlgebraTwo p) :
    lcsGradedPiece (unSubgroup p N).toSubgroup 1 :=
  unBracket p N (jSum p N a) (jSum p N b) + unBracket p N (jSum p N a) (jSum p N b)

private lemma betaN_lhs_def (N : ℕ) (a b : IwasawaAlgebraTwo p) :
    betaN_lhs p N a b =
      betaN p N (leftEmbed p a * rightEmbed p b - leftEmbed p b * rightEmbed p a) := rfl

private lemma betaN_lhs_add_right (N : ℕ) (a b₁ b₂ : IwasawaAlgebraTwo p) :
    betaN_lhs p N a (b₁ + b₂) = betaN_lhs p N a b₁ + betaN_lhs p N a b₂ := by
  have heq : leftEmbed p a * rightEmbed p (b₁ + b₂) - leftEmbed p (b₁ + b₂) * rightEmbed p a =
      (leftEmbed p a * rightEmbed p b₁ - leftEmbed p b₁ * rightEmbed p a) +
        (leftEmbed p a * rightEmbed p b₂ - leftEmbed p b₂ * rightEmbed p a) := by
    rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm]
  exact (congrArg (betaN p N) heq).trans (LinearMap.map_add (betaN p N) _ _)

private lemma betaN_lhs_smul_right (N : ℕ) (a : IwasawaAlgebraTwo p) (c : ℤ_[p])
    (b : IwasawaAlgebraTwo p) :
    betaN_lhs p N a (c • b) = c • betaN_lhs p N a b := by
  have heq : leftEmbed p a * rightEmbed p (c • b) - leftEmbed p (c • b) * rightEmbed p a =
      c • (leftEmbed p a * rightEmbed p b - leftEmbed p b * rightEmbed p a) := by
    rw [rightEmbed_smul, leftEmbed_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  exact (congrArg (betaN p N) heq).trans (LinearMap.map_smul (betaN p N) c _)

private lemma betaN_lhs_add_left (N : ℕ) (a₁ a₂ b : IwasawaAlgebraTwo p) :
    betaN_lhs p N (a₁ + a₂) b = betaN_lhs p N a₁ b + betaN_lhs p N a₂ b := by
  have heq : leftEmbed p (a₁ + a₂) * rightEmbed p b - leftEmbed p b * rightEmbed p (a₁ + a₂) =
      (leftEmbed p a₁ * rightEmbed p b - leftEmbed p b * rightEmbed p a₁) +
        (leftEmbed p a₂ * rightEmbed p b - leftEmbed p b * rightEmbed p a₂) := by
    rw [map_add, map_add, add_mul, mul_add, add_sub_add_comm]
  exact (congrArg (betaN p N) heq).trans (LinearMap.map_add (betaN p N) _ _)

private lemma betaN_lhs_smul_left (N : ℕ) (c : ℤ_[p]) (a b : IwasawaAlgebraTwo p) :
    betaN_lhs p N (c • a) b = c • betaN_lhs p N a b := by
  have heq : leftEmbed p (c • a) * rightEmbed p b - leftEmbed p b * rightEmbed p (c • a) =
      c • (leftEmbed p a * rightEmbed p b - leftEmbed p b * rightEmbed p a) := by
    rw [leftEmbed_smul, rightEmbed_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact (congrArg (betaN p N) heq).trans (LinearMap.map_smul (betaN p N) c _)

private lemma betaN_rhs_add_right (N : ℕ) (a b₁ b₂ : IwasawaAlgebraTwo p) :
    betaN_rhs p N a (b₁ + b₂) = betaN_rhs p N a b₁ + betaN_rhs p N a b₂ := by
  have h1 : jSum p N (b₁ + b₂) = jSum p N b₁ + jSum p N b₂ := LinearMap.map_add _ _ _
  have h2 := map_add (unBracket p N (jSum p N a)) (jSum p N b₁) (jSum p N b₂)
  have h3 := (congrArg (unBracket p N (jSum p N a)) h1).trans h2
  exact (congrArg (fun z ↦ z + z) h3).trans (add_add_add_comm _ _ _ _)

private lemma betaN_rhs_smul_right (N : ℕ) (a : IwasawaAlgebraTwo p) (c : ℤ_[p])
    (b : IwasawaAlgebraTwo p) :
    betaN_rhs p N a (c • b) = c • betaN_rhs p N a b := by
  have hs : jSum p N (c • b) = c • jSum p N b := LinearMap.map_smul (jSum p N) c b
  have h2 := congrArg (unBracket p N (jSum p N a)) hs
  have h3 := h2.trans (unBracket_smul_right p N c _ _)
  exact (congrArg (fun z ↦ z + z) h3).trans (smul_add c _ _).symm

private lemma betaN_rhs_add_left (N : ℕ) (a₁ a₂ b : IwasawaAlgebraTwo p) :
    betaN_rhs p N (a₁ + a₂) b = betaN_rhs p N a₁ b + betaN_rhs p N a₂ b := by
  have h1 : jSum p N (a₁ + a₂) = jSum p N a₁ + jSum p N a₂ := LinearMap.map_add _ _ _
  have h2 : unBracket p N (jSum p N a₁ + jSum p N a₂) (jSum p N b) =
      unBracket p N (jSum p N a₁) (jSum p N b) + unBracket p N (jSum p N a₂) (jSum p N b) := by
    rw [map_add, AddMonoidHom.add_apply]
  have h3 := (congrArg (fun w ↦ unBracket p N w (jSum p N b)) h1).trans h2
  exact (congrArg (fun z ↦ z + z) h3).trans (add_add_add_comm _ _ _ _)

private lemma betaN_rhs_smul_left (N : ℕ) (c : ℤ_[p]) (a b : IwasawaAlgebraTwo p) :
    betaN_rhs p N (c • a) b = c • betaN_rhs p N a b := by
  have hs : jSum p N (c • a) = c • jSum p N a := LinearMap.map_smul (jSum p N) c a
  have h2 := congrArg (fun w ↦ unBracket p N w (jSum p N b)) hs
  have h3 := h2.trans (unBracket_smul_left p N c _ _)
  exact (congrArg (fun z ↦ z + z) h3).trans (smul_add c _ _).symm

private lemma betaN_rhs_expand_right (N : ℕ) (a b : IwasawaAlgebraTwo p) :
    betaN_rhs p N a b = ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
      ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) b).coeff q) •
        (unBracket p N (jSum p N a) (jQ p N q) + unBracket p N (jSum p N a) (jQ p N q)) := by
  dsimp only [betaN_rhs]
  rw [jSum_apply p N b, map_sum]
  symm
  simp only [unBracket_smul_right, smul_add, Finset.sum_add_distrib]

private lemma betaN_rhs_expand_left (N : ℕ) (a b : IwasawaAlgebraTwo p) :
    betaN_rhs p N a b = ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
      ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) a).coeff q) •
        (unBracket p N (jQ p N q) (jSum p N b) + unBracket p N (jQ p N q) (jSum p N b)) := by
  dsimp only [betaN_rhs]
  rw [jSum_apply p N a, unBracket_sum_left]
  symm
  simp only [unBracket_smul_left, smul_add, Finset.sum_add_distrib]

private lemma betaN_comm_lhs_of_of (N : ℕ) (g₁ g₂ : AbelianQuot p) :
    betaN_lhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂) =
    betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂) := by
  have hmul : ∀ u v : AbelianQuot p,
      leftEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) u) *
        rightEmbed p (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) v) =
        completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (u, v) := by
    intro u v
    rw [leftEmbed_of, rightEmbed_of, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hl : betaN_lhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂) =
      unBracket p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂)) +
        unBracket p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂)) := by
    have h0 := congrArg (betaN p N) (congrArg₂ (· - ·) (hmul g₁ g₂) (hmul g₂ g₁))
    have hm := LinearMap.map_sub (betaN p N)
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₁, g₂))
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p × AbelianQuot p) (g₂, g₁))
    have hsub := congrArg₂ (· - ·) (betaN_of p N g₁ g₂) (betaN_of p N g₂ g₁)
    have hswap := unBracket_swap p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂))
    exact h0.trans (hm.trans (hsub.trans (by rw [hswap, sub_neg_eq_add])))
  have hr : betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)
      (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₂) =
      unBracket p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂)) +
        unBracket p N (jQ p N (QuotientGroup.mk g₁)) (jQ p N (QuotientGroup.mk g₂)) := by
    dsimp only [betaN_rhs]
    exact congrArg (fun z ↦ z + z)
      (congrArg₂ (fun u v ↦ unBracket p N u v) (jSum_of p N g₁) (jSum_of p N g₂))
  exact hl.trans hr.symm

private lemma betaN_lhs_zero_right (N : ℕ) (a : IwasawaAlgebraTwo p) :
    betaN_lhs p N a 0 = 0 := by
  have h0 : leftEmbed p a * rightEmbed p 0 - leftEmbed p 0 * rightEmbed p a = 0 := by simp
  exact (congrArg (betaN p N) h0).trans (map_zero _)

private lemma betaN_lhs_zero_left (N : ℕ) (b : IwasawaAlgebraTwo p) :
    betaN_lhs p N 0 b = 0 := by
  have h0 : leftEmbed p 0 * rightEmbed p b - leftEmbed p b * rightEmbed p 0 = 0 := by simp
  exact (congrArg (betaN p N) h0).trans (map_zero _)

private lemma betaN_rhs_zero_right (N : ℕ) (a : IwasawaAlgebraTwo p) :
    betaN_rhs p N a 0 = 0 := by
  have h0 : jSum p N 0 = 0 := map_zero _
  dsimp only [betaN_rhs]
  rw [h0, map_zero, add_zero]

private lemma betaN_rhs_zero_left (N : ℕ) (b : IwasawaAlgebraTwo p) :
    betaN_rhs p N 0 b = 0 := by
  have h0 : jSum p N 0 = 0 := map_zero _
  dsimp only [betaN_rhs]
  rw [h0, map_zero, AddMonoidHom.zero_apply, add_zero]

private lemma betaN_comm_lhs_of_left (N : ℕ) (g₁ : AbelianQuot p) (b : IwasawaAlgebraTwo p) :
    betaN_lhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) b =
      betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) b := by
  let _ := continuousSMul_lcsGradedPiece p N 1
  have hc_lhs : Continuous (betaN_lhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)) :=
    (continuous_betaN p N).comp
      ((continuous_const.mul (continuous_rightEmbed p)).sub
        ((continuous_leftEmbed p).mul continuous_const))
  have hc_rhs : Continuous (betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)) := by
    have heq : betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) =
        fun y ↦ ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
          ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) y).coeff q) •
            (unBracket p N
              (jSum p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)) (jQ p N q) +
            unBracket p N
              (jSum p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁)) (jQ p N q)) :=
      funext (betaN_rhs_expand_right p N _)
    rw [heq]
    refine continuous_finsetSum _ fun q _ ↦ ?_
    exact (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (AbelianQuot p) (vnAb p N) q).smul
      continuous_const
  have hsub : ((Submodule.span ℤ_[p]
      (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
        Set (IwasawaAlgebraTwo p)) ⊆
      {y | betaN_lhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) y =
        betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) y} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hg => obtain ⟨g₂, rfl⟩ := hg; exact betaN_comm_lhs_of_of p N g₁ g₂
    | zero =>
      exact (betaN_lhs_zero_right p N _).trans (betaN_rhs_zero_right p N _).symm
    | add y₁ y₂ _ _ ih1 ih2 =>
      rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢
      rw [betaN_lhs_add_right, betaN_rhs_add_right, ih1, ih2]
    | smul c y _ ih =>
      rw [Set.mem_ofPred_eq] at ih ⊢
      rw [betaN_lhs_smul_right, betaN_rhs_smul_right, ih]
  change b ∈ {y | betaN_lhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) y =
    betaN_rhs p N (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p) g₁) y}
  rw [← (isClosed_eq hc_lhs hc_rhs).closure_eq]
  exact closure_mono hsub
    ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
      Set.mem_univ b)

private lemma betaN_lhs_eq_betaN_rhs (N : ℕ) (r₁ r₂ : IwasawaAlgebraTwo p) :
    betaN_lhs p N r₁ r₂ = betaN_rhs p N r₁ r₂ := by
  let _ := continuousSMul_lcsGradedPiece p N 1
  have hc_lhs : Continuous (fun x : IwasawaAlgebraTwo p ↦ betaN_lhs p N x r₂) :=
    (continuous_betaN p N).comp
      (((continuous_leftEmbed p).mul continuous_const).sub
        (continuous_const.mul (continuous_rightEmbed p)))
  have hc_rhs : Continuous (fun x : IwasawaAlgebraTwo p ↦ betaN_rhs p N x r₂) := by
    have heq : (fun x : IwasawaAlgebraTwo p ↦ betaN_rhs p N x r₂) =
        fun x ↦ ∑ q : AbelianQuot p ⧸ (vnAb p N).toSubgroup,
          ((completedGroupAlgebra.proj ℤ_[p] (AbelianQuot p) (vnAb p N) x).coeff q) •
            (unBracket p N (jQ p N q) (jSum p N r₂) +
              unBracket p N (jQ p N q) (jSum p N r₂)) :=
      funext fun x ↦ betaN_rhs_expand_left p N x r₂
    rw [heq]
    refine continuous_finsetSum _ fun q _ ↦ ?_
    exact (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (AbelianQuot p) (vnAb p N) q).smul
      continuous_const
  have hsub : ((Submodule.span ℤ_[p]
      (Set.range (completedGroupAlgebra.of ℤ_[p] (AbelianQuot p)))) :
        Set (IwasawaAlgebraTwo p)) ⊆ {x | betaN_lhs p N x r₂ = betaN_rhs p N x r₂} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hg => obtain ⟨g₁, rfl⟩ := hg; exact betaN_comm_lhs_of_left p N g₁ r₂
    | zero =>
      exact (betaN_lhs_zero_left p N r₂).trans (betaN_rhs_zero_left p N r₂).symm
    | add x₁ x₂ _ _ ih1 ih2 =>
      rw [Set.mem_ofPred_eq] at ih1 ih2 ⊢
      rw [betaN_lhs_add_left, betaN_rhs_add_left, ih1, ih2]
    | smul c x _ ih =>
      rw [Set.mem_ofPred_eq] at ih ⊢
      rw [betaN_lhs_smul_left, betaN_rhs_smul_left, ih]
  change r₁ ∈ {x | betaN_lhs p N x r₂ = betaN_rhs p N x r₂}
  rw [← (isClosed_eq hc_lhs hc_rhs).closure_eq]
  exact closure_mono hsub
    ((completedGroupAlgebra.dense_span_range_of ℤ_[p] (AbelianQuot p)).closure_eq ▸
      Set.mem_univ r₁)

private lemma betaN_kzTheta_commBracket (N : ℕ) (r₁ r₂ : IwasawaAlgebraTwo p) :
    betaN p N (kzTheta p (commBracket p r₁ r₂)) =
      (2 : ℤ_[p]) • unBracket p N
        (jLin p N (freeCyclicActionEquiv p r₁)) (jLin p N (freeCyclicActionEquiv p r₂)) := by
  have h1 : betaN p N (kzTheta p (commBracket p r₁ r₂)) = betaN_lhs p N r₁ r₂ := by
    rw [kzTheta_commBracket]; rfl
  have h2 : betaN_rhs p N r₁ r₂ = (2 : ℤ_[p]) • unBracket p N
      (jLin p N (freeCyclicActionEquiv p r₁)) (jLin p N (freeCyclicActionEquiv p r₂)) := by
    have hterm : unBracket p N (jSum p N r₁) (jSum p N r₂) =
        unBracket p N (jLin p N (freeCyclicActionEquiv p r₁))
          (jLin p N (freeCyclicActionEquiv p r₂)) :=
      congrArg₂ (fun u v ↦ unBracket p N u v) (jSum_eq_jLin p N r₁) (jSum_eq_jLin p N r₂)
    exact (congrArg (fun z ↦ z + z) hterm).trans (two_smul ℤ_[p] _).symm
  exact h1.trans ((betaN_lhs_eq_betaN_rhs p N r₁ r₂).trans h2)

/-! ### 3. Vanishing in $\mathrm{gr}_1(U_N)$ and Compactness Intersection -/

private lemma betaN_kzTheta_eq_all (N : ℕ) (x : secondDerivedSubgroup p)
    (hx1 : (⟨x.1, derivedSubgroup_le_unSubgroup p N
      (secondDerivedSubgroup_le_derivedSubgroup p x.2)⟩ :
        (unSubgroup p N).toSubgroup) ∈ pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 1) :
    betaN p N (kzTheta p (Additive.ofMul (QuotientGroup.mk x))) =
      (2 : ℤ_[p]) • gradedMk 0 (unSubgroup p N).toSubgroup 1
        ⟨⟨x.1, derivedSubgroup_le_unSubgroup p N
          (secondDerivedSubgroup_le_derivedSubgroup p x.2)⟩, hx1⟩ := by
  let _ : CompactSpace (secondDerivedSubgroup p) :=
    isCompact_iff_compactSpace.mp (isClosed_secondDerivedSubgroup p).isCompact
  let _ := continuousSMul_lcsGradedPiece p N 1
  let S_eq : Subgroup (secondDerivedSubgroup p) :=
    { carrier := {y | ∀ hy1 : (⟨y.1, derivedSubgroup_le_unSubgroup p N
          (secondDerivedSubgroup_le_derivedSubgroup p y.2)⟩ : (unSubgroup p N).toSubgroup) ∈
          pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 1,
        betaN p N (kzTheta p (Additive.ofMul (QuotientGroup.mk y))) =
          (2 : ℤ_[p]) • gradedMk 0 (unSubgroup p N).toSubgroup 1
            ⟨⟨y.1, derivedSubgroup_le_unSubgroup p N
              (secondDerivedSubgroup_le_derivedSubgroup p y.2)⟩, hy1⟩}
      one_mem' := fun hy1 ↦ by
        have h1 : (⟨⟨(1 : secondDerivedSubgroup p).1, derivedSubgroup_le_unSubgroup p N
            (secondDerivedSubgroup_le_derivedSubgroup p (1 : secondDerivedSubgroup p).2)⟩,
            hy1⟩ : pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 1) = 1 :=
          Subtype.ext (Subtype.ext rfl)
        rw [h1, gradedMk_one, smul_zero]
        change betaN p N (kzTheta p 0) = 0
        rw [map_zero, map_zero]
      mul_mem' := fun {a b} ha hb hy1 ↦ by
        have ha1 := mem_pLowerCentralSeries_one_of_un1 p N a.2
        have hb1 := mem_pLowerCentralSeries_one_of_un1 p N b.2
        have hq : Additive.ofMul (QuotientGroup.mk (a * b) : QuotientD2D3 p) =
            Additive.ofMul (QuotientGroup.mk a) + Additive.ofMul (QuotientGroup.mk b) := by simp
        rw [hq, map_add, map_add, ha ha1, hb hb1, ← smul_add]
        congr 1
        rw [← gradedMk_mul]
        congr 1
      inv_mem' := fun {a} ha hy1 ↦ by
        have ha1 := mem_pLowerCentralSeries_one_of_un1 p N a.2
        have hq : Additive.ofMul (QuotientGroup.mk a⁻¹ : QuotientD2D3 p) =
            -(Additive.ofMul (QuotientGroup.mk a)) := by simp
        rw [hq, map_neg, map_neg, ha ha1, ← smul_neg]
        congr 1
        rw [← gradedMk_inv]
        congr 1 }
  let HF : Subgroup (freeProPTwo p) := S_eq.map (secondDerivedSubgroup p).subtype
  have hHF_closed : IsClosed (HF : Set (freeProPTwo p)) := by
    have hS_eq_set : (S_eq : Set (secondDerivedSubgroup p)) =
        {y | betaN p N (kzTheta p (Additive.ofMul (QuotientGroup.mk y))) =
          (2 : ℤ_[p]) • gradedMk 0 (unSubgroup p N).toSubgroup 1
            ⟨⟨y.1, derivedSubgroup_le_unSubgroup p N
              (secondDerivedSubgroup_le_derivedSubgroup p y.2)⟩,
              mem_pLowerCentralSeries_one_of_un1 p N y.2⟩} := by
      ext y; exact ⟨fun hy ↦ hy _, fun hy _ ↦ hy⟩
    have hS_cl : IsClosed (S_eq : Set (secondDerivedSubgroup p)) := by
      rw [hS_eq_set]
      refine isClosed_eq
        ((continuous_betaN p N).comp ((continuous_kzTheta p).comp
          (continuous_ofMul.comp QuotientGroup.continuous_mk)))
        (continuous_const.smul ((continuous_gradedMk 1).comp
          ((continuous_subtype_val.subtype_mk _).subtype_mk _)))
    exact (hS_cl.isCompact.image continuous_subtype_val).isClosed
  have hcomm_le : ⁅derivedSubgroup p, derivedSubgroup p⁆ ≤ HF := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have heq : ⁅a, b⁆ = commElem a⁻¹ b⁻¹ := by simp [commElem_def, commutatorElement_def]
    rw [heq]
    have hab2 : commElem a⁻¹ b⁻¹ ∈ secondDerivedSubgroup p :=
      Subgroup.le_topologicalClosure _
        (commElem_mem_commutator ((derivedSubgroup p).inv_mem ha) ((derivedSubgroup p).inv_mem hb))
    refine ⟨⟨commElem a⁻¹ b⁻¹, hab2⟩, fun hy1 ↦ ?_, rfl⟩
    let r₁ := (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨a⁻¹, (derivedSubgroup p).inv_mem ha⟩))
    let r₂ := (freeCyclicActionEquiv p).symm
      (Additive.ofMul (QuotientGroup.mk ⟨b⁻¹, (derivedSubgroup p).inv_mem hb⟩))
    have hbr := commBracket_eq_of_mk p (r₁ := r₁) (r₂ := r₂)
      (w₁ := ⟨a⁻¹, (derivedSubgroup p).inv_mem ha⟩)
      (w₂ := ⟨b⁻¹, (derivedSubgroup p).inv_mem hb⟩)
      ((freeCyclicActionEquiv p).apply_symm_apply _).symm
      ((freeCyclicActionEquiv p).apply_symm_apply _).symm
    change betaN p N (kzTheta p (Additive.ofMul (QuotientGroup.mk ⟨commElem a⁻¹ b⁻¹, hab2⟩))) = _
    rw [← hbr, betaN_kzTheta_commBracket]
    congr 1
    have hj1 : jLin p N (freeCyclicActionEquiv p r₁) =
        -gradedMkZero 0 (unSubgroup p N).toSubgroup ⟨a, derivedSubgroup_le_unSubgroup p N ha⟩ := by
      dsimp only [r₁]
      rw [(freeCyclicActionEquiv p).apply_symm_apply]
      change gradedMkZero 0 (unSubgroup p N).toSubgroup
        (⟨a, derivedSubgroup_le_unSubgroup p N ha⟩ : (unSubgroup p N).toSubgroup)⁻¹ = _
      exact gradedMkZero_inv _
    have hj2 : jLin p N (freeCyclicActionEquiv p r₂) =
        -gradedMkZero 0 (unSubgroup p N).toSubgroup ⟨b, derivedSubgroup_le_unSubgroup p N hb⟩ := by
      dsimp only [r₂]
      rw [(freeCyclicActionEquiv p).apply_symm_apply]
      change gradedMkZero 0 (unSubgroup p N).toSubgroup
        (⟨b, derivedSubgroup_le_unSubgroup p N hb⟩ : (unSubgroup p N).toSubgroup)⁻¹ = _
      exact gradedMkZero_inv _
    rw [hj1, hj2]
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
    change unBracket p N
        (gradedMkZero 0 (unSubgroup p N).toSubgroup ⟨a, derivedSubgroup_le_unSubgroup p N ha⟩)
        (gradedMkZero 0 (unSubgroup p N).toSubgroup ⟨b, derivedSubgroup_le_unSubgroup p N hb⟩) = _
    rw [unBracket_gradedMkZero]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change ((⁅(⟨a, derivedSubgroup_le_unSubgroup p N ha⟩ : (unSubgroup p N).toSubgroup),
      (⟨b, derivedSubgroup_le_unSubgroup p N hb⟩ : (unSubgroup p N).toSubgroup)⁆ :
      (unSubgroup p N).toSubgroup) : freeProPTwo p) = commElem a⁻¹ b⁻¹
    simp [commElem_def, commutatorElement_def]
  have hD2_le_HF : secondDerivedSubgroup p ≤ HF :=
    Subgroup.topologicalClosure_minimal _ hcomm_le hHF_closed
  obtain ⟨x', hx', hxx'⟩ := hD2_le_HF x.2
  have hxx : x' = x := Subtype.ext hxx'
  subst hxx; exact hx' hx1

private lemma mem_un2_of_kzTheta_eq_zero (N : ℕ) (d₂ : secondDerivedSubgroup p)
    (hm : kzTheta p (Additive.ofMul (QuotientGroup.mk d₂)) = 0) :
    (d₂ : freeProPTwo p) ∈ un2 p N := by
  have hd2_gr1 := mem_pLowerCentralSeries_one_of_un1 p N d₂.2
  have h2smul : (2 : ℤ_[p]) • gradedMk 0 (unSubgroup p N).toSubgroup 1
      ⟨⟨d₂.1, derivedSubgroup_le_unSubgroup p N
        (secondDerivedSubgroup_le_derivedSubgroup p d₂.2)⟩, hd2_gr1⟩ = 0 := by
    rw [← betaN_kzTheta_eq_all p N d₂ hd2_gr1, hm, map_zero]
  obtain ⟨eU⟩ := freeProP.nonempty_continuousMulEquiv_freeProP_openSubgroup_index
    (unSubgroup p N).toOpenSubgroup
    (Fin (1 + (unSubgroup p N).toSubgroup.index * (Nat.card (Fin 2) - 1))) (Nat.card_fin _)
  let H_free := freeProP p (Fin (1 + (unSubgroup p N).toSubgroup.index * (Nat.card (Fin 2) - 1)))
  have _ : Module.Free ℤ_[p] (lcsGradedPiece H_free 1) := inferInstance
  let eGr : lcsGradedPiece (unSubgroup p N).toSubgroup 1 ≃ₗ[ℤ_[p]] lcsGradedPiece H_free 1 :=
    { toFun := gradedMap 0 (eU : (unSubgroup p N).toSubgroup →* H_free) eU.continuous 1
      invFun := gradedMap 0 (eU.symm : H_free →* (unSubgroup p N).toSubgroup)
        eU.symm.continuous 1
      left_inv := gradedMap_symm_gradedMap eU 1
      right_inv := fun z ↦ by
        obtain ⟨y, rfl⟩ := gradedMk_surjective 1 z
        rw [gradedMap_gradedMk, gradedMap_gradedMk]
        congr 1; exact Subtype.ext (eU.apply_symm_apply y)
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        rw [RingHom.id_apply]
        exact (isProP_unSubgroup p N).gradedMap_smul (isProP_freeProP p _)
          (eU : (unSubgroup p N).toSubgroup →* H_free) eU.continuous c z }
  have hgr_eq : gradedMk 0 (unSubgroup p N).toSubgroup 1
      ⟨⟨d₂.1, derivedSubgroup_le_unSubgroup p N
        (secondDerivedSubgroup_le_derivedSubgroup p d₂.2)⟩, hd2_gr1⟩ = 0 := by
    apply eGr.injective
    rw [map_zero]
    have h2' : (2 : ℤ_[p]) • eGr (gradedMk 0 (unSubgroup p N).toSubgroup 1
        ⟨⟨d₂.1, derivedSubgroup_le_unSubgroup p N
          (secondDerivedSubgroup_le_derivedSubgroup p d₂.2)⟩, hd2_gr1⟩) = 0 := by
      rw [← map_smul, h2smul, map_zero]
    exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
  rw [gradedMk_eq_zero_iff] at hgr_eq
  have hmem_map : (d₂ : freeProPTwo p) ∈
      (pLowerCentralSeries 0 (unSubgroup p N).toSubgroup 2).map
        (unSubgroup p N).toSubgroup.subtype :=
    ⟨⟨d₂.1, derivedSubgroup_le_unSubgroup p N
      (secondDerivedSubgroup_le_derivedSubgroup p d₂.2)⟩, hgr_eq, rfl⟩
  rw [map_pLowerCentralSeries_two p (unSubgroup p N).isClosed] at hmem_map
  exact hmem_map

private lemma exists_un2_le_thirdDerived_sup (W : OpenNormalSubgroup (freeProPTwo p)) :
    ∃ N : ℕ, un2 p N ≤ thirdDerivedSubgroup p ⊔ W.toSubgroup := by
  have hex_N : ∃ N : ℕ, (unSubgroup p N).toSubgroup ≤ derivedSubgroup p ⊔ W.toSubgroup := by
    let D_sup_W : Subgroup (freeProPTwo p) := derivedSubgroup p ⊔ W.toSubgroup
    have hDW_open : IsOpen (D_sup_W : Set (freeProPTwo p)) :=
      Subgroup.isOpen_mono le_sup_right W.toOpenSubgroup.isOpen
    let K_comp (N : ℕ) : Set (freeProPTwo p) :=
      (unSubgroup p N).toSubgroup \ (D_sup_W : Set (freeProPTwo p))
    have hK_cl : ∀ N : ℕ, IsClosed (K_comp N) := fun N ↦ (unSubgroup p N).isClosed.sdiff hDW_open
    by_contra hnone; push Not at hnone
    have hK_ne : ∀ N : ℕ, (K_comp N).Nonempty := fun N ↦ by
      obtain ⟨x, hxU, hxW⟩ := IsConcreteLE.not_le_iff_exists.mp (hnone N)
      exact ⟨x, hxU, hxW⟩
    have hK_anti : ∀ i : ℕ, K_comp (i + 1) ⊆ K_comp i := fun i x ⟨hxU, hxW⟩ ↦
      ⟨unSubgroup_antitone p (Nat.le_succ i) hxU, hxW⟩
    obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K_comp hK_anti hK_ne (hK_cl 0).isCompact hK_cl
    have hx₀_D : x₀ ∈ derivedSubgroup p := by
      rw [← iInf_unSubgroup p, Subgroup.mem_iInf]
      exact fun N ↦ (Set.mem_iInter.mp hx₀ N).1
    exact (Set.mem_iInter.mp hx₀ 0).2 (Subgroup.mem_sup_left hx₀_D)
  obtain ⟨N, hN_le⟩ := hex_N
  have _ : W.toSubgroup.Normal := W.isNormal'
  have hW_sup_closed : IsClosed ((secondDerivedSubgroup p ⊔ W.toSubgroup :
      Subgroup (freeProPTwo p)) : Set (freeProPTwo p)) :=
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right W.toOpenSubgroup.isOpen)
  have hW_sup_closed3 : IsClosed ((thirdDerivedSubgroup p ⊔ W.toSubgroup :
      Subgroup (freeProPTwo p)) : Set (freeProPTwo p)) :=
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right W.toOpenSubgroup.isOpen)
  have hUN1_le : un1 p N ≤ secondDerivedSubgroup p ⊔ W.toSubgroup := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hW_sup_closed
    rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨d₁, hd₁, w₁, hw₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hN_le ha)
    obtain ⟨d₂', hd₂', w₂, hw₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hN_le hb)
    have hid : ⁅d₁ * w₁, d₂' * w₂⁆ = ⁅d₁, d₂'⁆ * (⁅d₁, d₂'⁆⁻¹ * ⁅d₁ * w₁, d₂' * w₂⁆) := by group
    rw [hid]
    refine Subgroup.mul_mem_sup
      (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hd₁ hd₂')) ?_
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' W.toSubgroup _ = 1
    simp [commutatorElement_def, (QuotientGroup.eq_one_iff _).mpr hw₁,
      (QuotientGroup.eq_one_iff _).mpr hw₂]
    group
  have hUN2_le : un2 p N ≤ thirdDerivedSubgroup p ⊔ W.toSubgroup := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hW_sup_closed3
    rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨d₁, hd₁, w₁, hw₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hUN1_le ha)
    obtain ⟨d₂', hd₂', w₂, hw₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hN_le hb)
    have hid : ⁅d₁ * w₁, d₂' * w₂⁆ = ⁅d₁, d₂'⁆ * (⁅d₁, d₂'⁆⁻¹ * ⁅d₁ * w₁, d₂' * w₂⁆) := by group
    rw [hid]
    refine Subgroup.mul_mem_sup
      (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hd₁ hd₂')) ?_
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' W.toSubgroup _ = 1
    simp [commutatorElement_def, (QuotientGroup.eq_one_iff _).mpr hw₁,
      (QuotientGroup.eq_one_iff _).mpr hw₂]
    group
  exact ⟨N, hUN2_le⟩

/-- **Proposition `\ref{KZprop}`**:
`kzTheta p : Additive (QuotientD2D3 p) →ₗ[ℤ_[p]] DiagIwasawaTwo p` is injective. -/
theorem kzTheta_injective : Function.Injective (kzTheta p) := by
  refine (injective_iff_map_eq_zero (kzTheta p)).mpr fun m hm ↦ ?_
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective m
  obtain ⟨d₂, rfl⟩ := QuotientGroup.mk_surjective q
  apply Additive.toMul.injective
  rw [toMul_ofMul, toMul_zero, QuotientGroup.eq_one_iff]
  change (d₂ : freeProPTwo p) ∈ thirdDerivedSubgroup p
  rw [Subgroup.eq_iInf_sup_openNormalSubgroup (thirdDerivedSubgroup p)
    (isClosed_thirdDerivedSubgroup p), Subgroup.mem_iInf]
  intro W
  obtain ⟨N, hUN2_le⟩ := exists_un2_le_thirdDerived_sup p W
  exact hUN2_le (mem_un2_of_kzTheta_eq_zero p N d₂ hm)

end KZInjectivity

end Papers.arxiv_2505_04816

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmiloud Chil, "About the relatively
   uniform completion of a principal ideal", arXiv:2507.01507, https://arxiv.org/abs/2507.01507.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_01507/README.md.
-/

public import Papers.arxiv_2507_01507.UniformCompletionExample

/-!
# Counterexample to Lemma 1 and Example 2 in `arXiv:2507.01507`

This module formalizes the complete counterexample disproving Lemma 1, Example 2, and the
invalid uniformity-preservation step in Elmiloud Chil,
*About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`), under standard
Lean axioms:

1. **Relatively uniform closure characterization of `(E_u)^{ru}`**:
   Every element `B ∈ VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)`
   represents a continuous function `f : C(UnitInterval, ℝ)` that can be approximated `u`-uniformly
   (`|q(t) - f(t)| ≤ ε * t`) by elements `q ∈ VectorLattice.principalOrderIdeal idUnit`.
2. **Disproof of Example 2**:
   - `not_mem_range_principalOrderIdealHom_uniformCompletion`: exhibits `f ∈ (C([0, 1], ℝ))_u`
     (namely `t ↦ t sin(1/t)`) whose image in `DedekindCompletion PiecewiseLinearUnit` lies in
     `(E^{ru})_u` (`(principalOrderIdeal (uniformCompletionHom idUnit)).map ...`) but not in
     `(E_u)^{ru}` (`(uniformCompletion (principalOrderIdeal idUnit)).map ...`).
   - `uniformCompletion_principalOrderIdeal_idUnit_ssubset`: strict inclusion
     `(E_u)^{ru} < (E^{ru})_u`.
   - `not_exists_rieszEquiv_uniformCompletion_idUnit_comm`: there is no Riesz isomorphism
     `(E_u)^{ru} ≃ (E^{ru})_u` commuting with the canonical embeddings of `E_u`.
3. **Disproof of Lemma 1**:
   - `not_forall_archimedean_uniformCompletion_principalOrderIdeal_eq`: explicit negation of the
     universal claim `(E_x)^{ru} = (E^{ru})_x` for nonzero `x` in an Archimedean vector lattice `E`,
     witnessed by `E = PiecewiseLinearUnit` and `x = idUnit`.
4. **Disproof of the uniform-vs-relatively-uniform convergence step**:
   - `subtypeRieszHom_mem_principalOrderIdeal_idContUnit` and
     `exists_uniform_convergent_not_relUniformlyConvergent_in_principalOrderIdeal`: exhibits a
     sequence `(q_n)` in `E_u` converging uniformly on `[0, 1]` to `f ∈ (C([0, 1], ℝ))_u` that
     fails to converge relatively uniformly to `f` inside `(C([0, 1], ℝ))_u`.

## Main declarations

- `subtypeRieszHom_mem_principalOrderIdeal_idContUnit`
- `not_mem_range_principalOrderIdealHom_uniformCompletion`
- `uniformCompletion_principalOrderIdeal_idUnit_ssubset`
- `not_exists_rieszEquiv_uniformCompletion_idUnit_comm`
- `not_forall_archimedean_uniformCompletion_principalOrderIdeal_eq`
- `exists_uniform_convergent_not_relUniformlyConvergent_in_principalOrderIdeal`

## Source correspondence

Disproves Lemma 1, Example 2, and the proof step claiming that uniform convergence on `[0, 1]` in
`E_u` implies relatively uniform convergence in `(C[0, 1])_u` in Section 1 of Elmiloud Chil,
*About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`).
-/

namespace Papers.arxiv_2507_01507

open PaperLib
open scoped Topology Papers.arxiv_2507_01507

public section

/-! ### Section 1: Relatively Uniform Closure Characterization of `(E_u)^{ru}` -/

section ClosureCharacterization

private def IsApproxByIdeal
    (B : VectorLattice.DedekindCompletion (VectorLattice.principalOrderIdeal idUnit)) : Prop :=
  ∃ f : C(UnitInterval, ℝ),
    VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit B =
      continuousMapUnitToDedekindCompletion f ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ q : PiecewiseLinearUnit,
        q ∈ VectorLattice.principalOrderIdeal idUnit ∧
        ∀ t : UnitInterval, |q.1 t - f t| ≤ ε * t.1

private theorem isRelUniformlyClosed_isApproxByIdeal :
    VectorLattice.IsRelUniformlyClosed
      {B : VectorLattice.DedekindCompletion (VectorLattice.principalOrderIdeal idUnit) |
        IsApproxByIdeal B} := by
  rw [VectorLattice.isRelUniformlyClosed_iff]
  intro B A W hB ⟨hW0, hBW⟩
  let I := VectorLattice.principalOrderIdeal idUnit
  let u₀ : I := ⟨idUnit, VectorLattice.mem_principalOrderIdeal_self idUnit⟩
  have hu₀_nonneg : (0 : I) ≤ u₀ := Subtype.coe_le_coe.mp zero_le_idUnit
  obtain ⟨w, hw⟩ := VectorLattice.DedekindCompletion.exists_of_ge W
  obtain ⟨C, hCw⟩ := (VectorLattice.isStrongOrderUnit_principalOrderIdeal zero_le_idUnit).2 w
  have hW_le : W ≤ ((C : ℝ) + 1) •
      ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I) u₀) := by
    have hCw' : |w| ≤ ((C : ℝ) + 1) • u₀ := by
      rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul ℝ]
      exact hCw.trans (le_add_of_nonneg_right hu₀_nonneg)
    calc W ≤ VectorLattice.DedekindCompletion.of w := hw
      _ ≤ VectorLattice.DedekindCompletion.of |w| :=
          VectorLattice.DedekindCompletion.of_le_iff.mpr (le_abs_self w)
      _ ≤ VectorLattice.DedekindCompletion.of (((C : ℝ) + 1) • u₀) :=
          VectorLattice.DedekindCompletion.of_le_iff.mpr hCw'
      _ = ((C : ℝ) + 1) • VectorLattice.DedekindCompletion.of u₀ := map_smul _ _ _
  choose f hf_eq hf_approx using hB
  let φ := VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit
  have hC_pos : 0 < (C : ℝ) + 1 := by positivity
  have hf_cauchy : VectorLattice.IsUniformlyCauchyWithin f idContUnit := by
    refine ⟨fun t ↦ t.2.1, fun ε hε ↦ ?_⟩
    have hδ : 0 < ε / ((C : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := (VectorLattice.IsUniformlyConvergentWithin.isUniformlyCauchyWithin
      ⟨hW0, hBW⟩).2 (ε / ((C : ℝ) + 1)) hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hB_le : |B m - B n| ≤
        ε • ((VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
          u₀) := by
      calc |B m - B n| ≤ (ε / ((C : ℝ) + 1)) • W := hN m hm n hn
        _ ≤ (ε / ((C : ℝ) + 1)) •
              (((C : ℝ) + 1) • VectorLattice.DedekindCompletion.of u₀) :=
            smul_le_smul_of_nonneg_left hW_le hδ.le
        _ = ε • VectorLattice.DedekindCompletion.of u₀ := by
            rw [smul_smul]; congr 1; field_simp
    have hφ_le := OrderHomClass.mono φ hB_le
    dsimp only [φ] at hφ_le
    rw [RieszHom.map_abs, map_sub, map_smul, hf_eq m, hf_eq n,
      VectorLattice.DedekindCompletion.principalOrderIdealHom_of idUnit u₀,
      ← continuousMapUnitToDedekindCompletion_idContUnit, ← map_sub, ← RieszHom.map_abs,
      ← map_smul, continuousMapUnitToDedekindCompletion_le_iff] at hφ_le
    exact hφ_le
  obtain ⟨g, _, hg_conv⟩ := isRelUniformlyComplete_continuousMapUnit f idContUnit hf_cauchy
  refine ⟨g, ?_, fun ε hε ↦ ?_⟩
  · have hconv1 : VectorLattice.IsRelUniformlyConvergent (fun n ↦ φ (B n)) (φ A) :=
      VectorLattice.IsUniformlyConvergentWithin.isRelUniformlyConvergent
        (VectorLattice.IsUniformlyConvergentWithin.map φ ⟨hW0, hBW⟩)
    have hconv2 : VectorLattice.IsRelUniformlyConvergent
        (fun n ↦ φ (B n)) (continuousMapUnitToDedekindCompletion g) := by
      have h0 : (0 : C(UnitInterval, ℝ)) ≤ idContUnit := fun t : UnitInterval ↦ t.2.1
      have hmap := VectorLattice.IsUniformlyConvergentWithin.isRelUniformlyConvergent
        (VectorLattice.IsUniformlyConvergentWithin.map
          continuousMapUnitToDedekindCompletion ⟨h0, hg_conv⟩)
      have hseq : (fun n ↦ continuousMapUnitToDedekindCompletion (f n)) = fun n ↦ φ (B n) := by
        funext n; exact (hf_eq n).symm
      rwa [hseq] at hmap
    exact hconv1.eq_of_isArchimedean hconv2
  · obtain ⟨N, hN⟩ := hg_conv (ε / 2) (half_pos hε)
    obtain ⟨q, hq_mem, hq_approx⟩ := hf_approx N (ε / 2) (half_pos hε)
    refine ⟨q, hq_mem, fun t ↦ ?_⟩
    have hfN_t : |f N t - g t| ≤ (ε / 2) * t.1 := hN N le_rfl t
    calc |q.1 t - g t| = |(q.1 t - f N t) + (f N t - g t)| := by ring_nf
      _ ≤ |q.1 t - f N t| + |f N t - g t| := abs_add_le _ _
      _ ≤ (ε / 2) * t.1 + (ε / 2) * t.1 := add_le_add (hq_approx t) hfN_t
      _ = ε * t.1 := by ring

private theorem isApproxByIdeal_of_mem_uniformCompletion
    {B : VectorLattice.DedekindCompletion (VectorLattice.principalOrderIdeal idUnit)}
    (hB : B ∈ VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)) :
    IsApproxByIdeal B := by
  let I := VectorLattice.principalOrderIdeal idUnit
  have hrange : Set.range
      (VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I) ⊆
      {C : VectorLattice.DedekindCompletion I | IsApproxByIdeal C} := by
    rintro _ ⟨x, rfl⟩
    refine ⟨subtypeRieszHom x.1, ?_, fun ε hε ↦ ⟨x.1, x.2, fun t ↦ ?_⟩⟩
    · rw [VectorLattice.DedekindCompletion.principalOrderIdealHom_of idUnit x,
        continuousMapUnitToDedekindCompletion_subtypeRieszHom]
    · simp only [subtypeRieszHom_apply, sub_self, abs_zero]
      exact mul_nonneg hε.le t.2.1
  exact VectorLattice.relUniformClosure_minimal hrange isRelUniformlyClosed_isApproxByIdeal
    (VectorLattice.mem_uniformCompletion_iff.mp hB)

end ClosureCharacterization

/-! ### Section 2: Disproof of Example 2 and Lemma 1 -/

/-- **Counterexample to Example 2 (`arXiv:2507.01507`)**: there exists `f : C(UnitInterval, ℝ)`
(namely `t ↦ t sin(1/t)`) in `principalOrderIdeal idContUnit` whose canonical image in
`DedekindCompletion PiecewiseLinearUnit` belongs to
`(principalOrderIdeal (uniformCompletionHom idUnit)).map`
`(uniformCompletion PiecewiseLinearUnit).subtype`
but not to
`(uniformCompletion (principalOrderIdeal idUnit)).map`
`(DedekindCompletion.principalOrderIdealHom idUnit)`. -/
theorem not_mem_range_principalOrderIdealHom_uniformCompletion :
    ∃ f : C(UnitInterval, ℝ),
      f ∈ VectorLattice.principalOrderIdeal idContUnit ∧
      continuousMapUnitToDedekindCompletion f ∈
        (VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)).map
          (VectorLattice.uniformCompletion PiecewiseLinearUnit).subtype ∧
      continuousMapUnitToDedekindCompletion f ∉
        (VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)).map
          (VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit) := by
  obtain ⟨f, hf_mem, hf_not⟩ := exists_principalOrderIdeal_idContUnit_not_idUnit_approx
  refine ⟨f, hf_mem, ?_, ?_⟩
  · have hq_ex : ∀ n : ℕ, ∃ q : PiecewiseLinearUnit,
        q ∈ VectorLattice.principalOrderIdeal idUnit ∧
        ∀ t : UnitInterval, |q.1 t - f t| ≤ ((n + 1 : ℝ)⁻¹) := fun n ↦
      exists_piecewiseLinear_idUnit_uniform_approx hf_mem (inv_pos.mpr (by positivity))
    choose q _ hq_unif using hq_ex
    have hconv : VectorLattice.IsUniformlyConvergentWithin
        (fun n ↦ VectorLattice.DedekindCompletion.of (q n))
        (continuousMapUnitToDedekindCompletion f)
        (VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit)) := by
      refine ⟨VectorLattice.DedekindCompletion.of_le_iff.mpr (fun _ : UnitInterval ↦ zero_le_one),
        fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_inv : ((n + 1 : ℝ)⁻¹) ≤ ε := by
        have hle_n : 1 / ε ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
        rw [div_le_iff₀ hε, mul_comm] at hle_n
        have hmul : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) ≤ ε * ((n : ℝ) + 1) := by
          rw [inv_mul_cancel₀ hpos_n.ne']; exact hle_n
        exact le_of_mul_le_mul_right hmul hpos_n
      have hle_cont : |subtypeRieszHom (q n) - f| ≤ ε • (1 : C(UnitInterval, ℝ)) := fun t ↦ by
        change |(q n).1 t - f t| ≤ ε * 1
        exact (hq_unif n t).trans (by linarith)
      have hle_ded := OrderHomClass.mono continuousMapUnitToDedekindCompletion hle_cont
      have hone_ded : continuousMapUnitToDedekindCompletion (1 : C(UnitInterval, ℝ)) =
          VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit) :=
        continuousMapUnitToDedekindCompletion_subtypeRieszHom 1
      simpa only [RieszHom.map_abs, map_sub, map_smul,
        continuousMapUnitToDedekindCompletion_subtypeRieszHom, hone_ded] using hle_ded
    have hf_ucomp : continuousMapUnitToDedekindCompletion f ∈
        VectorLattice.uniformCompletion PiecewiseLinearUnit :=
      VectorLattice.mem_uniformCompletion_iff.mpr
        ((VectorLattice.isRelUniformlyClosed_iff.mp
          (VectorLattice.isRelUniformlyClosed_relUniformClosure _))
          (fun n ↦ VectorLattice.DedekindCompletion.of (q n))
          (continuousMapUnitToDedekindCompletion f)
          (VectorLattice.DedekindCompletion.of (1 : PiecewiseLinearUnit))
          (fun n ↦ VectorLattice.subset_relUniformClosure _ ⟨q n, rfl⟩)
          hconv)
    obtain ⟨M, hM, hfM⟩ := idContUnit_isOrderUnit_principalOrderIdeal hf_mem
    have hu_nonneg : (0 : VectorLattice.uniformCompletion PiecewiseLinearUnit) ≤
        VectorLattice.uniformCompletionHom idUnit :=
      Subtype.coe_le_coe.mp
        ((VectorLattice.coe_uniformCompletionHom_apply idUnit).symm ▸
          VectorLattice.DedekindCompletion.of_le_iff.mpr zero_le_idUnit)
    refine ⟨⟨continuousMapUnitToDedekindCompletion f, hf_ucomp⟩,
      (VectorLattice.mem_principalOrderIdeal_iff_of_nonneg hu_nonneg).mpr
        ⟨M, hM, Subtype.coe_le_coe.mp ?_⟩, rfl⟩
    have hle_ded := OrderHomClass.mono continuousMapUnitToDedekindCompletion hfM
    simpa only [VectorLattice.RieszSubspace.coe_abs, VectorLattice.RieszSubspace.coe_smul,
      VectorLattice.coe_uniformCompletionHom_apply, RieszHom.map_abs, map_smul,
      continuousMapUnitToDedekindCompletion_idContUnit] using hle_ded
  · rintro ⟨B, hB_mem, hB_eq⟩
    obtain ⟨g, hg_eq, hg_approx⟩ := isApproxByIdeal_of_mem_uniformCompletion hB_mem
    have hgf : g = f := continuousMapUnitToDedekindCompletion_injective (hg_eq.symm.trans hB_eq)
    obtain ⟨q, _, hq⟩ := hg_approx (1 / 2) (by norm_num)
    exact hf_not q fun t ↦ hgf ▸ hq t

/-- **Strict inclusion `(E_u)^{ru} ⊊ (E^{ru})_u` for `E = PiecewiseLinearUnit` and `u = idUnit`**,
refuting the equality claimed in Example 2 of `arXiv:2507.01507`. -/
theorem uniformCompletion_principalOrderIdeal_idUnit_ssubset :
    (VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit)).map
        (VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit) <
      (VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)).map
        (VectorLattice.uniformCompletion PiecewiseLinearUnit).subtype := by
  refine lt_of_le_of_ne (VectorLattice.uniformCompletion_principalOrderIdeal_subset idUnit) ?_
  intro heq
  obtain ⟨f, _, hf_in, hf_out⟩ := not_mem_range_principalOrderIdealHom_uniformCompletion
  rw [heq] at hf_out
  exact hf_out hf_in

/-- There is no Riesz isomorphism
`RieszEquiv ℝ (uniformCompletion (principalOrderIdeal idUnit))`
`(principalOrderIdeal (uniformCompletionHom idUnit))`
commuting with the canonical embeddings of `principalOrderIdeal idUnit`. -/
theorem not_exists_rieszEquiv_uniformCompletion_idUnit_comm :
    ¬ ∃ e : RieszEquiv ℝ
        (VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal idUnit))
        (VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)),
      ∀ y : VectorLattice.principalOrderIdeal idUnit,
        ((e (VectorLattice.uniformCompletionHom y) :
            VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)) :
          VectorLattice.uniformCompletion PiecewiseLinearUnit) =
          VectorLattice.uniformCompletionHom y.1 := by
  rintro ⟨e, hcomm⟩
  let I := VectorLattice.principalOrderIdeal idUnit
  let ψ₁ : RieszHom ℝ (VectorLattice.uniformCompletion I)
      (VectorLattice.DedekindCompletion PiecewiseLinearUnit) :=
    (VectorLattice.DedekindCompletion.principalOrderIdealHom idUnit).comp
      (VectorLattice.uniformCompletion I).subtype
  let ψ₂ : RieszHom ℝ (VectorLattice.uniformCompletion I)
      (VectorLattice.DedekindCompletion PiecewiseLinearUnit) :=
    ((VectorLattice.uniformCompletion PiecewiseLinearUnit).subtype.comp
      (VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)).subtype).comp
      e.toRieszHom
  have hψ_le : ∀ A : VectorLattice.uniformCompletion I, ψ₁ A ≤ ψ₂ A := by
    intro A
    refine (VectorLattice.DedekindCompletion.isLUB_principalOrderIdealHom idUnit
      (A : VectorLattice.DedekindCompletion I)).2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_ded : (VectorLattice.DedekindCompletion.of : I →ₗ[ℝ] VectorLattice.DedekindCompletion I)
        y ≤ (A : VectorLattice.DedekindCompletion I) :=
      DedekindCut.principal_le_iff.mpr hy
    have hyA : VectorLattice.uniformCompletionHom y ≤ A :=
      Subtype.coe_le_coe.mp ((VectorLattice.coe_uniformCompletionHom_apply y).symm ▸ hy_ded)
    have hmono := OrderHomClass.mono ψ₂ hyA
    have hy_val : ψ₂ (VectorLattice.uniformCompletionHom y) =
        VectorLattice.DedekindCompletion.of y.1 := by
      change (((e (VectorLattice.uniformCompletionHom y) :
          VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)) :
        VectorLattice.uniformCompletion PiecewiseLinearUnit) :
          VectorLattice.DedekindCompletion PiecewiseLinearUnit) =
        VectorLattice.DedekindCompletion.of y.1
      rw [hcomm y, VectorLattice.coe_uniformCompletionHom_apply]
    rwa [hy_val] at hmono
  have hψ_eq : ∀ A : VectorLattice.uniformCompletion I, ψ₁ A = ψ₂ A := fun A ↦
    le_antisymm (hψ_le A) (by
      have hneg := hψ_le (-A)
      simpa only [map_neg, neg_le_neg_iff] using hneg)
  obtain ⟨f, _, hf_in, hf_out⟩ := not_mem_range_principalOrderIdealHom_uniformCompletion
  obtain ⟨z, hz_mem, hz⟩ := hf_in
  let z' : VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit) :=
    ⟨z, hz_mem⟩
  refine hf_out ⟨(e.symm z' : VectorLattice.DedekindCompletion I), (e.symm z').2, ?_⟩
  have h1 : ψ₁ (e.symm z') = ψ₂ (e.symm z') := hψ_eq (e.symm z')
  have h2 : ψ₂ (e.symm z') = continuousMapUnitToDedekindCompletion f := by
    change (((e (e.symm z') :
        VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom idUnit)) :
      VectorLattice.uniformCompletion PiecewiseLinearUnit) :
        VectorLattice.DedekindCompletion PiecewiseLinearUnit) =
      continuousMapUnitToDedekindCompletion f
    rw [RieszEquiv.apply_symm_apply]
    exact hz
  exact h1.trans h2

/-- **Disproof of Lemma 1 (`arXiv:2507.01507`)**: it is false that for every Archimedean real vector
lattice `E` and every nonzero `x : E`, the relatively uniform completion `(E_x)^{ru}` of the
principal order ideal `E_x` coincides with the principal order ideal `(E^{ru})_x` of the
relatively uniform completion `E^{ru}`. -/
theorem not_forall_archimedean_uniformCompletion_principalOrderIdeal_eq :
    ¬ ∀ (E : Type) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
        [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] (x : E),
      x ≠ 0 →
      (VectorLattice.uniformCompletion (VectorLattice.principalOrderIdeal x)).map
          (VectorLattice.DedekindCompletion.principalOrderIdealHom x) =
        (VectorLattice.principalOrderIdeal (VectorLattice.uniformCompletionHom x)).map
          (VectorLattice.uniformCompletion E).subtype := fun hall ↦
  uniformCompletion_principalOrderIdeal_idUnit_ssubset.ne
    (hall PiecewiseLinearUnit idUnit idUnit_ne_zero)

/-! ### Section 3: Disproof of the Uniform vs. Relatively Uniform Convergence Step -/

/-- `subtypeRieszHom` maps `VectorLattice.principalOrderIdeal idUnit` into
`VectorLattice.principalOrderIdeal idContUnit`. -/
theorem subtypeRieszHom_mem_principalOrderIdeal_idContUnit {q : PiecewiseLinearUnit}
    (hq : q ∈ VectorLattice.principalOrderIdeal idUnit) :
    subtypeRieszHom q ∈ VectorLattice.principalOrderIdeal idContUnit := by
  obtain ⟨c, hc, hqc⟩ := VectorLattice.mem_principalOrderIdeal_iff.mp hq
  exact VectorLattice.mem_principalOrderIdeal_iff.mpr ⟨c, hc, fun t ↦ hqc t⟩

/-- **Disproof of the invalid proof step in `arXiv:2507.01507`**: there exist a sequence `(q_n)` in
`VectorLattice.principalOrderIdeal idUnit` and an element
`f ∈ VectorLattice.principalOrderIdeal idContUnit` such that `q_n` converges uniformly on `[0, 1]`
to `f`, yet `(q_n)` does not converge relatively uniformly to `f` inside
`VectorLattice.principalOrderIdeal idContUnit`. -/
theorem exists_uniform_convergent_not_relUniformlyConvergent_in_principalOrderIdeal :
    ∃ (q : ℕ → VectorLattice.principalOrderIdeal idUnit)
      (f : C(UnitInterval, ℝ))
      (hf : f ∈ VectorLattice.principalOrderIdeal idContUnit),
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : UnitInterval, |(q n).1.1 t - f t| ≤ ε) ∧
      ¬ VectorLattice.IsRelUniformlyConvergent
          (fun n ↦ (⟨subtypeRieszHom (q n).1,
            subtypeRieszHom_mem_principalOrderIdeal_idContUnit (q n).2⟩ :
              VectorLattice.principalOrderIdeal idContUnit))
          ⟨f, hf⟩ := by
  obtain ⟨f, hf_mem, hf_not⟩ := exists_principalOrderIdeal_idContUnit_not_idUnit_approx
  have hq_ex : ∀ n : ℕ, ∃ q : PiecewiseLinearUnit,
      q ∈ VectorLattice.principalOrderIdeal idUnit ∧
      ∀ t : UnitInterval, |q.1 t - f t| ≤ ((n + 1 : ℝ)⁻¹) := fun n ↦
    exists_piecewiseLinear_idUnit_uniform_approx hf_mem (inv_pos.mpr (by positivity))
  choose q_raw hq_mem hq_unif using hq_ex
  refine ⟨fun n ↦ ⟨q_raw n, hq_mem n⟩, f, hf_mem, fun ε hε ↦ ?_, fun hru ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_inv : ((n + 1 : ℝ)⁻¹) ≤ ε := by
      have hle_n : 1 / ε ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [div_le_iff₀ hε, mul_comm] at hle_n
      have hmul : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) ≤ ε * ((n : ℝ) + 1) := by
        rw [inv_mul_cancel₀ hpos_n.ne']; exact hle_n
      exact le_of_mul_le_mul_right hmul hpos_n
    exact (hq_unif n t).trans hn_inv
  · obtain ⟨w, _, hw_conv⟩ := VectorLattice.isRelUniformlyConvergent_iff.mp hru
    obtain ⟨M, hM0, hwM⟩ := idContUnit_isOrderUnit_principalOrderIdeal w.2
    have hM1_pos : 0 < M + 1 := by linarith
    have hw_le : ∀ t : UnitInterval, w.1 t ≤ (M + 1) * t.1 := fun t ↦ by
      have h1 : w.1 t ≤ |w.1 t| := le_abs_self _
      have h2 : |w.1 t| ≤ M * t.1 := by
        have h := hwM t
        simpa [abs_of_nonneg t.2.1] using h
      nlinarith [t.2.1]
    obtain ⟨N, hN⟩ := hw_conv ((1 / 2) / (M + 1)) (by positivity)
    refine hf_not (q_raw N) fun t ↦ ?_
    have hN_t : |(q_raw N).1 t - f t| ≤ ((1 / 2) / (M + 1)) * w.1 t := hN N le_rfl t
    calc |(q_raw N).1 t - f t| ≤ ((1 / 2) / (M + 1)) * w.1 t := hN_t
      _ ≤ ((1 / 2) / (M + 1)) * ((M + 1) * t.1) :=
          mul_le_mul_of_nonneg_left (hw_le t) (by positivity)
      _ = (1 / 2) * t.1 := by field_simp

end

end Papers.arxiv_2507_01507

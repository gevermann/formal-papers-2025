module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.SemidirectProduct
public import Papers.arxiv_2510_16638.ToricMonoidOpenBridge

import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Standard Torus Action and Grading Bridges for Active Monoids

Helper module for Section 5 of Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), constructing the left-right $(T \times T)$-torus action homomorphism
`stdThetaHom`, the standard semidirect-to-toric ring isomorphism `stdSemidirectToricEquiv`, and the
toric grading criterion `graded_of_torusAct_invariant` under standard Lean axioms.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric
open scoped CategoryTheory.MonObj TensorProduct

namespace Papers.arxiv_2510_16638

universe u

/-- Projection from the dual lattice $M = \mathrm{Hom}(\mathbb{Z}^{k+r}, \mathbb{Z})$ onto the
orthogonal lattice $M(\tau) = \tau^\perp \cap M$ along the standard dual ray basis
`stdDualRayA`. -/
noncomputable def stdPerpProj (k r : ℕ) :
    ((Fin (k + r) → ℤ) →+ ℤ) →+
      conePerpLattice (stdIntegralLattice (k + r))
        (stdOrthantFaceCone_isRegularCone k r).toIsToricCone :=
  let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
  let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
  let ha := (isDualRaySection_iff (hi := hi) (hτ := hτ)).mp (stdDualRayA_isDual k r)
  { toFun := fun u =>
      ⟨u - ∑ ρ : ToricRay τ, u (primitiveGenerator hi hτ ρ) • (stdDualRayA k r ρ).1,
       mem_conePerpLattice_iff.mpr fun ρ' => by
        rw [AddMonoidHom.sub_apply,
          show (∑ ρ, u (primitiveGenerator hi hτ ρ) • (stdDualRayA k r ρ).1)
              (primitiveGenerator hi hτ ρ') =
            ∑ ρ, (u (primitiveGenerator hi hτ ρ) • (stdDualRayA k r ρ).1)
              (primitiveGenerator hi hτ ρ') from
            map_sum (AddMonoidHom.eval (primitiveGenerator hi hτ ρ')) _ _,
          Finset.sum_eq_single ρ' (fun ρ _ hne => by
            simp [ha.2 ρ ρ' hne.symm])
            (fun hm => absurd (Finset.mem_univ ρ') hm)]
        simp [ha.1 ρ']⟩
    map_zero' := Subtype.ext <| by simp
    map_add' := fun u v => Subtype.ext <| by
      change u + v - ∑ ρ, (u _ + v _) • (stdDualRayA k r ρ).1 =
        (u - ∑ ρ, u _ • (stdDualRayA k r ρ).1) + (v - ∑ ρ, v _ • (stdDualRayA k r ρ).1)
      simp_rw [add_zsmul, Finset.sum_add_distrib]; abel }

/-- `stdPerpProj` acts as the identity on elements of `conePerpLattice`. -/
theorem stdPerpProj_mem_perp (k r : ℕ)
    (m : conePerpLattice (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone) : stdPerpProj k r m.1 = m :=
  Subtype.ext <| by
    change m.1 - ∑ ρ, m.1 (primitiveGenerator _ _ ρ) • (stdDualRayA k r ρ).1 = m.1
    rw [Finset.sum_eq_zero fun ρ _ => by
      rw [mem_conePerpLattice_iff.mp m.2 ρ, zero_zsmul], sub_zero]

/-- `stdPerpProj` annihilates every standard dual ray vector `stdDualRayA k r ρ₀`. -/
theorem stdPerpProj_ray (k r : ℕ) (ρ₀ : ToricRay (stdOrthantFaceCone k r)) :
    stdPerpProj k r (stdDualRayA k r ρ₀).1 = 0 :=
  have ha := (isDualRaySection_iff (hi := stdIntegralLattice (k + r))
    (hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone)).mp (stdDualRayA_isDual k r)
  Subtype.ext <| by
    change (stdDualRayA k r ρ₀).1 -
      ∑ ρ, (stdDualRayA k r ρ₀).1 (primitiveGenerator _ _ ρ) • (stdDualRayA k r ρ).1 = 0
    rw [Finset.sum_eq_single ρ₀ (fun ρ _ hne => by rw [ha.2 ρ₀ ρ hne, zero_zsmul])
      (fun hm => absurd (Finset.mem_univ ρ₀) hm), ha.1 ρ₀, one_zsmul, sub_self]

/-- On the dual semigroup $\tau^\vee \cap M$, `stdPerpProj` agrees with `perpPart`. -/
theorem stdPerpProj_eq_perpPart (k r : ℕ)
    (u : dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)) :
    stdPerpProj k r u.1 = perpPart (stdDualRayA_isDual k r) u := by
  have hdec := congrArg Subtype.val (dualSemigroup_decompose (stdDualRayA_isDual k r) u)
  rw [AddSubmonoid.coe_add,
    show (∑ ρ, (u.1 (primitiveGenerator _ _ ρ)).toNat • stdDualRayA k r ρ).1 =
      ∑ ρ, ((u.1 (primitiveGenerator _ _ ρ)).toNat • stdDualRayA k r ρ).1 from
      map_sum (dualSemigroup _ _).subtype _ _] at hdec
  apply Subtype.ext
  change u.1 - ∑ ρ, u.1 (primitiveGenerator _ _ ρ) • (stdDualRayA k r ρ).1 =
    (perpPart (stdDualRayA_isDual k r) u).1
  rw [sub_eq_iff_eq_add]; conv_lhs => rw [hdec]
  congr 1; exact Finset.sum_congr rfl fun ρ _ => by
    have hu0 := (mem_dualSemigroup_iff_primitiveGenerator (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone u.1).mp u.2 ρ
    change (u.1 (primitiveGenerator _ _ ρ)).toNat • (stdDualRayA k r ρ).1 = _
    rw [← natCast_zsmul, Int.toNat_of_nonneg hu0]

/-- Right-action character weight map $M \to \mathbb{Z}^r$ obtained by composing `stdPerpProj` with
`stdOrthantFacePerpEquiv`. -/
noncomputable def stdWtR (k r : ℕ) : ((Fin (k + r) → ℤ) →+ ℤ) →+ (Fin r → ℤ) :=
  (stdOrthantFacePerpEquiv k r).toAddMonoidHom.comp (stdPerpProj k r)

/-- `stdWtR` vanishes on every standard dual ray vector. -/
theorem stdWtR_ray (k r : ℕ) (ρ : ToricRay (stdOrthantFaceCone k r)) :
    stdWtR k r (stdDualRayA k r ρ).1 = 0 := by
  simp [stdWtR, stdPerpProj_ray]

/-- `stdWtR` agrees with `stdOrthantFacePerpEquiv` on `conePerpLattice`. -/
theorem stdWtR_perp (k r : ℕ)
    (m : conePerpLattice (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone) :
    stdWtR k r m.1 = stdOrthantFacePerpEquiv k r m := by
  simp [stdWtR, stdPerpProj_mem_perp]

/-- Left-action character weight map $M \to \mathbb{Z}^r$ twisting `stdWtR` by the torus weights
$\chi_1, \dots, \chi_k$ along the first $k$ coordinates. -/
noncomputable def stdWtL {k r : ℕ} (χ : Fin k → (Fin r → ℤ)) :
    ((Fin (k + r) → ℤ) →+ ℤ) →+ (Fin r → ℤ) :=
  stdWtR k r +
    { toFun := fun u => ∑ j : Fin k, u (Pi.single (Fin.castAdd r j) 1) • χ j
      map_zero' := by simp
      map_add' := fun _ _ => by
        simp only [AddMonoidHom.add_apply, add_zsmul, Finset.sum_add_distrib] }

/-- On a standard dual ray vector, `stdWtL χ` evaluates to the corresponding weight $\chi_j$. -/
theorem stdWtL_ray {k r : ℕ} (χ : Fin k → (Fin r → ℤ))
    (ρ : ToricRay (stdOrthantFaceCone k r)) :
    stdWtL χ (stdDualRayA k r ρ).1 = χ (stdOrthantFaceRayEquiv k r ρ) := by
  have ha := (isDualRaySection_iff (hi := stdIntegralLattice (k + r))
    (hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone)).mp (stdDualRayA_isDual k r)
  change stdOrthantFacePerpEquiv k r (stdPerpProj k r (stdDualRayA k r ρ).1) +
    ∑ j : Fin k, (stdDualRayA k r ρ).1 (Pi.single (Fin.castAdd r j) 1) • χ j = _
  rw [stdPerpProj_ray, map_zero, zero_add, ← (stdOrthantFaceRayEquiv k r).sum_comp,
    Finset.sum_eq_single ρ (fun ρ' _ hne => by
      rw [← primitiveGenerator_stdOrthantFaceRayEquiv, ha.2 ρ ρ' hne, zero_zsmul])
      (fun hm => absurd (Finset.mem_univ ρ) hm),
    ← primitiveGenerator_stdOrthantFaceRayEquiv, ha.1 ρ, one_zsmul]

/-- On `conePerpLattice`, `stdWtL χ` agrees with `stdOrthantFacePerpEquiv`. -/
theorem stdWtL_perp {k r : ℕ} (χ : Fin k → (Fin r → ℤ))
    (m : conePerpLattice (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone) :
    stdWtL χ m.1 = stdOrthantFacePerpEquiv k r m := by
  change stdOrthantFacePerpEquiv k r (stdPerpProj k r m.1) +
    ∑ j : Fin k, m.1 (Pi.single (Fin.castAdd r j) 1) • χ j = _
  rw [stdPerpProj_mem_perp, ← (stdOrthantFaceRayEquiv k r).sum_comp,
    Finset.sum_eq_zero fun ρ _ => by
      rw [← primitiveGenerator_stdOrthantFaceRayEquiv,
        mem_conePerpLattice_iff.mp m.2 ρ, zero_zsmul],
    add_zero]

private lemma baer_additive_units (K : Type*) [Field K] [IsAlgClosed K] :
    Module.Baer ℤ (Additive Kˣ) := fun I g => by
  let a : ℤ := Submodule.IsPrincipal.generator I
  have hspan : I = Ideal.span {a} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  by_cases ha0 : a = 0
  · refine ⟨0, fun k hk => ?_⟩
    have hk0 : k = 0 := by rw [hspan, ha0, Ideal.span_singleton_zero] at hk; exact hk
    subst hk0; simp [show (⟨0, hk⟩ : I) = 0 from rfl]
  · have hm_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
    have hm_mem : (a.natAbs : ℤ) ∈ I :=
      hspan ▸ Ideal.mem_span_singleton.mpr (Int.dvd_natAbs.mpr dvd_rfl)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (Additive.toMul (g ⟨(a.natAbs : ℤ), hm_mem⟩) : Kˣ).1 hm_pos
    let d : Additive Kˣ := Additive.ofMul (Units.mk0 r fun h0 => Units.ne_zero _
      (by rw [h0, zero_pow (Nat.ne_of_gt hm_pos)] at hr; exact hr.symm))
    have hd : (a.natAbs : ℤ) • d = g ⟨(a.natAbs : ℤ), hm_mem⟩ := by
      rw [natCast_zsmul]; exact Additive.toMul.injective (Units.ext (by simp [d, hr]))
    refine ⟨LinearMap.toSpanSingleton ℤ (Additive Kˣ) d, fun k hk => ?_⟩
    rcases Int.natAbs_dvd.mpr (Ideal.mem_span_singleton.mp (hspan ▸ hk)) with ⟨q, rfl⟩
    conv_lhs => rw [LinearMap.toSpanSingleton_apply, mul_comm, mul_zsmul, hd]
    rw [← map_zsmul]; congr 1; ext; simp [mul_comm]

/-- Evaluation homomorphism from the convolution group $T(K)$ of a diagonalized torus to characters
$\mathrm{Hom}(\mathbb{Z}^r, K^\times)$. -/
noncomputable def evalTorusOfBialgEquiv {K : Type u} [Field K] {r : ℕ}
    {T : CommHopfAlgCat.{u} K} (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ))) :
    WithConv (T →ₐ[K] K) →* (Multiplicative (Fin r → ℤ) →* Kˣ) where
  toFun t :=
    { toFun := fun g =>
        Units.mk0 (t.ofConv (eT.symm (MonoidAlgebra.single g (1 : K)))) fun h0 => by
          have h1 : t.ofConv (eT.symm (MonoidAlgebra.single g 1)) *
              t.ofConv (eT.symm (MonoidAlgebra.single g⁻¹ 1)) = 1 := by
            rw [← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
              ← MonoidAlgebra.one_def, map_one, map_one]
          rw [h0, zero_mul] at h1; exact zero_ne_one h1
      map_one' := Units.ext <| by
        change t.ofConv (eT.symm (MonoidAlgebra.single 1 1)) = 1
        rw [← MonoidAlgebra.one_def, map_one, map_one]
      map_mul' := fun g₁ g₂ => Units.ext <| by
        change t.ofConv (eT.symm (MonoidAlgebra.single (g₁ * g₂) 1)) = _
        conv_lhs => rw [← one_mul (1 : K), ← MonoidAlgebra.single_mul_single, map_mul, map_mul]
        rfl }
  map_one' := MonoidHom.ext fun g => Units.ext <| by
    change Coalgebra.counit (R := K) (eT.symm (MonoidAlgebra.single g (1 : K))) = 1
    rw [CoalgHomClass.counit_comp_apply]; simp
  map_mul' t₁ t₂ := MonoidHom.ext fun g => Units.ext <| by
    have h : Coalgebra.comul (R := K) (eT.symm (MonoidAlgebra.single g (1 : K))) =
        eT.symm (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K]
          eT.symm (MonoidAlgebra.single g (1 : K)) := by
      simp
    change (t₁ * t₂).ofConv (eT.symm (MonoidAlgebra.single g (1 : K))) =
      t₁.ofConv (eT.symm (MonoidAlgebra.single g (1 : K))) *
        t₂.ofConv (eT.symm (MonoidAlgebra.single g (1 : K)))
    rw [AlgHom.convMul_apply, h, Algebra.TensorProduct.lift_tmul]

/-- Underlying field value of `evalTorusOfBialgEquiv eT t g`. -/
theorem evalTorusOfBialgEquiv_val {K : Type u} [Field K] {r : ℕ} {T : CommHopfAlgCat.{u} K}
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
    (t : WithConv (T →ₐ[K] K)) (g : Multiplicative (Fin r → ℤ)) :
    (evalTorusOfBialgEquiv eT t g : K) = t.ofConv (eT.symm (MonoidAlgebra.single g (1 : K))) := by
  simp [evalTorusOfBialgEquiv]

/-- Torus-action homomorphism $\theta : T(K) \times T(K) \to \mathbb{T}_N(K)$ corresponding to the
left-right multiplication action $(t_1, t_2) \cdot x = t_1 x t_2^{-1}$. -/
noncomputable def stdThetaHom {K : Type u} [Field K] {k r : ℕ}
    {T : CommHopfAlgCat.{u} K} (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
    (χ : Fin k → (Fin r → ℤ)) :
    WithConv (T →ₐ[K] K) × WithConv (T →ₐ[K] K) →* LatticeTorus K (Fin (k + r) → ℤ) where
  toFun p :=
    let f₁ := evalTorusOfBialgEquiv eT p.1; let f₂ := evalTorusOfBialgEquiv eT p.2
    { toFun := fun g => f₁ (Multiplicative.ofAdd (stdWtL χ (Multiplicative.toAdd g))) *
        (f₂ (Multiplicative.ofAdd (stdWtR k r (Multiplicative.toAdd g))))⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        change f₁ (Multiplicative.ofAdd (stdWtL χ (Multiplicative.toAdd a +
            Multiplicative.toAdd b))) * (f₂ (Multiplicative.ofAdd (stdWtR k r
            (Multiplicative.toAdd a + Multiplicative.toAdd b))))⁻¹ = _
        rw [map_add (stdWtL χ), map_add (stdWtR k r), ofAdd_add, ofAdd_add, map_mul f₁, map_mul f₂,
          mul_inv, mul_mul_mul_comm] }
  map_one' := MonoidHom.ext fun _ => by simp
  map_mul' p q := MonoidHom.ext fun _ => by
    change evalTorusOfBialgEquiv eT (p.1 * q.1) _ * (evalTorusOfBialgEquiv eT (p.2 * q.2) _)⁻¹ =
      (evalTorusOfBialgEquiv eT p.1 _ * (evalTorusOfBialgEquiv eT p.2 _)⁻¹) *
        (evalTorusOfBialgEquiv eT q.1 _ * (evalTorusOfBialgEquiv eT q.2 _)⁻¹)
    rw [map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, mul_inv, mul_mul_mul_comm]

/-- Evaluation formula for `stdThetaHom eT χ`. -/
theorem stdThetaHom_apply {K : Type u} [Field K] {k r : ℕ} {T : CommHopfAlgCat.{u} K}
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
    (χ : Fin k → (Fin r → ℤ)) (p : WithConv (T →ₐ[K] K) × WithConv (T →ₐ[K] K))
    (g : Multiplicative ((Fin (k + r) → ℤ) →+ ℤ)) :
    stdThetaHom eT χ p g =
      evalTorusOfBialgEquiv eT p.1 (Multiplicative.ofAdd (stdWtL χ (Multiplicative.toAdd g))) *
        (evalTorusOfBialgEquiv eT p.2
          (Multiplicative.ofAdd (stdWtR k r (Multiplicative.toAdd g))))⁻¹ := by
  simp [stdThetaHom]

/-- When the torus weights $\chi_1, \dots, \chi_k \in \mathbb{Z}^r$ are $\mathbb{Z}$-linearly
independent over an algebraically closed field $K$, the left-right torus homomorphism
`stdThetaHom eT χ` is surjective onto the acting torus $\mathbb{T}_N(K)$. -/
theorem stdThetaHom_surjective {K : Type u} [Field K] [IsAlgClosed K] {k r : ℕ}
    {T : CommHopfAlgCat.{u} K} (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
    {χ : Fin k → (Fin r → ℤ)} (hχ : LinearIndependent ℤ χ) :
    Function.Surjective (stdThetaHom eT χ) := fun τ₀ => by
  classical
  let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
  let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
  let f : (Fin k → ℤ) →+ (Fin r → ℤ) := (Fintype.linearCombination ℤ χ).toAddMonoidHom
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun c hc =>
    funext <| Fintype.linearIndependent_iff.mp hχ c
      (by simpa [f, Fintype.linearCombination_apply] using hc)
  let eval₀ : (Fin k → ℤ) →+ Additive Kˣ :=
    { toFun := fun c => ∑ j : Fin k, c j • Additive.ofMul
        (τ₀ (Multiplicative.ofAdd (stdDualRayA k r ((stdOrthantFaceRayEquiv k r).symm j)).1))
      map_zero' := by simp
      map_add' := fun _ _ => by simp [add_zsmul, Finset.sum_add_distrib] }
  obtain ⟨ψ₁, hψ₁⟩ :=
    Module.Baer.extension_property_addMonoidHom (baer_additive_units K) f hf_inj eval₀
  let ψ₂ : (Fin r → ℤ) →+ Additive Kˣ := ψ₁ -
    { toFun := fun v => ∑ s : Fin r, v s • Additive.ofMul (τ₀ (Multiplicative.ofAdd
        ((stdOrthantFacePerpEquiv k r).symm (Pi.single s (1 : ℤ))).1))
      map_zero' := by simp
      map_add' := fun _ _ => by simp [add_zsmul, Finset.sum_add_distrib] }
  let mkPt : ((Fin r → ℤ) →+ Additive Kˣ) → WithConv (T →ₐ[K] K) := fun ψ =>
    WithConv.toConv ((MonoidAlgebra.lift K K (Multiplicative (Fin r → ℤ))
      { toFun := fun g => ((Additive.toMul (ψ (Multiplicative.toAdd g)) : Kˣ) : K)
        map_one' := by simp
        map_mul' := fun a b => by
          change ((Additive.toMul (ψ (Multiplicative.toAdd a +
            Multiplicative.toAdd b)) : Kˣ) : K) = _
          rw [map_add]; rfl }).comp eT.toAlgEquiv.toAlgHom)
  have hev : ∀ (ψ : (Fin r → ℤ) →+ Additive Kˣ) (v : Fin r → ℤ),
      evalTorusOfBialgEquiv eT (mkPt ψ) (Multiplicative.ofAdd v) = Additive.toMul (ψ v) :=
    fun ψ v => Units.ext <| by
      change (MonoidAlgebra.lift K K (Multiplicative (Fin r → ℤ)) _)
        (eT (eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd v) (1 : K)))) = _
      rw [BialgEquiv.apply_symm_apply]; simp
  refine ⟨(mkPt ψ₁, mkPt ψ₂), MonoidHom.ext fun g => ?_⟩
  rw [← ofAdd_toAdd g]; set u := Multiplicative.toAdd g
  have hray : ∀ ρ : ToricRay τ, stdThetaHom eT χ (mkPt ψ₁, mkPt ψ₂)
      (Multiplicative.ofAdd (stdDualRayA k r ρ).1) =
        τ₀ (Multiplicative.ofAdd (stdDualRayA k r ρ).1) := fun ρ => by
    change evalTorusOfBialgEquiv eT (mkPt ψ₁)
        (Multiplicative.ofAdd (stdWtL χ (stdDualRayA k r ρ).1)) *
      (evalTorusOfBialgEquiv eT (mkPt ψ₂)
        (Multiplicative.ofAdd (stdWtR k r (stdDualRayA k r ρ).1)))⁻¹ = _
    rw [stdWtL_ray, stdWtR_ray, ofAdd_zero, map_one, inv_one, mul_one, hev]
    let j := stdOrthantFaceRayEquiv k r ρ
    have hfj : f (Pi.single j (1 : ℤ)) = χ j := by
      change ∑ i : Fin k, (Pi.single j (1 : ℤ) : Fin k → ℤ) i • χ i = χ j
      rw [Finset.sum_eq_single j (fun _ _ hne => by simp [Pi.single_eq_of_ne hne])
        (fun hm => absurd (Finset.mem_univ j) hm)]; simp
    have h1 := congrArg (fun φ => Additive.toMul (φ (Pi.single j (1 : ℤ)))) hψ₁
    simp only [AddMonoidHom.comp_apply, hfj, eval₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1
    rw [Finset.sum_eq_single j (fun _ _ hne => by simp [Pi.single_eq_of_ne hne])
      (fun hm => absurd (Finset.mem_univ j) hm)] at h1; simpa [j] using h1
  have hperp : ∀ m : conePerpLattice hi hτ, stdThetaHom eT χ (mkPt ψ₁, mkPt ψ₂)
      (Multiplicative.ofAdd m.1) = τ₀ (Multiplicative.ofAdd m.1) := fun m => by
    let v := stdOrthantFacePerpEquiv k r m
    change evalTorusOfBialgEquiv eT (mkPt ψ₁) (Multiplicative.ofAdd (stdWtL χ m.1)) *
      (evalTorusOfBialgEquiv eT (mkPt ψ₂) (Multiplicative.ofAdd (stdWtR k r m.1)))⁻¹ = _
    rw [stdWtL_perp, stdWtR_perp, hev, hev]
    have hm_eq : m.1 =
        ∑ s : Fin r, v s • ((stdOrthantFacePerpEquiv k r).symm (Pi.single s 1)).1 := by
      have hv : v = ∑ s : Fin r, v s • (Pi.single s (1 : ℤ) : Fin r → ℤ) := funext fun s => by
        simp only [Finset.sum_apply, zsmul_eq_mul]
        rw [Finset.sum_eq_single s (fun _ _ hne => by simp [Pi.single_eq_of_ne hne.symm])
          (fun hm => absurd (Finset.mem_univ s) hm)]; simp
      have hms : m = ∑ s : Fin r, v s • (stdOrthantFacePerpEquiv k r).symm (Pi.single s 1) :=
        (stdOrthantFacePerpEquiv k r).injective <| by
          rw [map_sum]; conv_lhs => rw [show stdOrthantFacePerpEquiv k r m = v from rfl, hv]
          exact Finset.sum_congr rfl fun s _ => by rw [map_zsmul, AddEquiv.apply_symm_apply]
      exact (congrArg Subtype.val hms).trans
        (by rw [show (∑ s : Fin r, v s • (stdOrthantFacePerpEquiv k r).symm (Pi.single s 1)).1 =
          ∑ s : Fin r, (v s • (stdOrthantFacePerpEquiv k r).symm (Pi.single s 1)).1 from
            map_sum (conePerpLattice hi hτ).subtype _ _]; rfl)
    rw [hm_eq, ofAdd_sum, map_prod, show Additive.toMul (ψ₁ v) * (Additive.toMul (ψ₂ v))⁻¹ =
        Additive.toMul (ψ₁ v - ψ₂ v) from rfl,
      show ψ₁ v - ψ₂ v = ∑ s : Fin r, v s • Additive.ofMul (τ₀ (Multiplicative.ofAdd
        ((stdOrthantFacePerpEquiv k r).symm (Pi.single s (1 : ℤ))).1)) by simp [ψ₂], toMul_sum]
    exact Finset.prod_congr rfl fun s _ => by rw [ofAdd_zsmul, map_zpow]; rfl
  have hu_dec : u = (stdPerpProj k r u).1 +
      ∑ ρ : ToricRay τ, u (primitiveGenerator hi hτ ρ) • (stdDualRayA k r ρ).1 := by
    change u = (u - _) + _; abel
  conv_lhs => rw [hu_dec]
  conv_rhs => rw [hu_dec]
  rw [ofAdd_add, map_mul, map_mul, hperp, ofAdd_sum, map_prod, map_prod]
  congr 1; exact Finset.prod_congr rfl fun ρ _ => by rw [ofAdd_zsmul, map_zpow, map_zpow, hray]

private theorem coordHopf_inr_formulas {K : Type u} [Field K] {H T : CommHopfAlgCat.{u} K}
    (A : TauCeti.GrpObj.Action T.grpObj H.grpObj) :
    (∀ h : H, A.coordinateInr.hom (coordHopfEquiv A (h ⊗ₜ[K] (1 : T))) =
      algebraMap K T (Coalgebra.counit (R := K) h)) ∧
    (∀ t : T, A.coordinateInr.hom (coordHopfEquiv A ((1 : H) ⊗ₜ[K] t)) = t) := by
  let L : CommAlgCat K := .of K T; let g : WithConv (T →ₐ[K] L) := .toConv (.id K T)
  let m : Opposite.op L ⟶ MonoidalCategoryStruct.tensorObj H.grpObj T.grpObj :=
    (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (.op L)).symm
      (A.coordinateInr.hom.mapDomain g)
  have hm : m.unop.hom = (A.coordinateInr.hom.mapDomain g).ofConv := by
    change ((TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (.op L)).symm
      (A.coordinateInr.hom.mapDomain g)).unop.hom = _
    rw [TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply]; rfl
  refine ⟨fun h => ?_, fun t => ?_⟩
  · have h1 := congrArg (fun p =>
      (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv H (.op L) p.left).ofConv h)
      (A.pointMulEquiv_mapDomain_coordinateInr L g)
    change (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv H (.op L)
        ((A.pointMulEquiv (.op L)) m).left).ofConv h =
      (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv H (.op L) 1).ofConv h at h1
    rw [TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_apply,
      TauCeti.GrpObj.Action.pointMulEquiv_left, unop_comp, WithConv.ofConv_toConv,
      CommAlgCat.hom_comp, AlgHom.comp_apply, hm, map_one, BialgHom.mapDomain_apply] at h1
    exact h1
  · have h1 := congrArg (fun p =>
      (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv T (.op L) p.right).ofConv t)
      (A.pointMulEquiv_mapDomain_coordinateInr L g)
    change (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv T (.op L)
        ((A.pointMulEquiv (.op L)) m).right).ofConv t =
      (TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv T (.op L)
        ((TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv T (.op L)).symm g)).ofConv t at h1
    rw [TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv_apply,
      TauCeti.GrpObj.Action.pointMulEquiv_right, unop_comp, WithConv.ofConv_toConv,
      CommAlgCat.hom_comp, AlgHom.comp_apply, hm, MulEquiv.apply_symm_apply,
      BialgHom.mapDomain_apply] at h1
    exact h1

/-- Identifies the coordinate Hopf algebra of a diagonalized semidirect product
$U \leftthreetimes T$ with the standard toric ring `ToricRing K hi (stdOrthantFaceCone k r)`,
intertwining comultiplication with `semidirectComulAlgHom` and tracking the torus inclusion
`coordinateInr` on ray and orthogonal monomials. -/
theorem stdSemidirectToricEquiv {K : Type u} [Field K] {k r : ℕ}
    {U T : CommHopfAlgCat.{u} K} (act : TauCeti.GrpObj.Action T.grpObj U.grpObj)
    (eU : U ≃ₐc[K] SymmetricAlgebra K (Fin k → K))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ))) (χ : Fin k → (Fin r → ℤ))
    (hwt : ∀ j : Fin k,
      act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
        eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) ⊗ₜ[K]
          eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) :
    let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
    let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
    ∃ eG : act.coordinateHopfAlgebra ≃ₐ[K] ToricRing K hi τ,
      (semidirectComulAlgHom K hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)).comp
          eG.toAlgHom =
        (Algebra.TensorProduct.map eG.toAlgHom eG.toAlgHom).comp
          (Bialgebra.comulAlgHom K act.coordinateHopfAlgebra) ∧
      (∀ m : conePerpLattice hi hτ,
        eT (act.coordinateInr.hom (eG.symm (charMonomial K
          ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩))) =
          MonoidAlgebra.single (Multiplicative.ofAdd (stdOrthantFacePerpEquiv k r m)) (1 : K)) ∧
      (∀ ρ : ToricRay τ,
        eT (act.coordinateInr.hom (eG.symm (charMonomial K (stdDualRayA k r ρ)))) = 0) := by
  classical
  intro hi τ hτ
  have ha := (isDualRaySection_iff (hi := hi) (hτ := hτ)).mp (stdDualRayA_isDual k r)
  let eI := stdOrthantFaceRayEquiv k r; let eM := stdOrthantFacePerpEquiv k r
  let Iι : Fin k → U := fun j => eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))
  let Ts : (Fin r → ℤ) → MonoidAlgebra K (Multiplicative (Fin r → ℤ)) := fun m =>
    MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)
  let toU : U →ₐ[K] ToricRing K hi τ :=
    (SymmetricAlgebra.lift ((Pi.basisFun K (Fin k)).constr K fun j =>
      charMonomial K (stdDualRayA k r (eI.symm j)))).comp eU.toAlgEquiv.toAlgHom
  let toT : T →ₐ[K] ToricRing K hi τ :=
    (MonoidAlgebra.lift K (ToricRing K hi τ) (Multiplicative (Fin r → ℤ))
      { toFun := fun m => let m' := eM.symm (Multiplicative.toAdd m)
          charMonomial K ⟨m'.1, conePerpLattice_mem_dualSemigroup m'⟩
        map_one' := by
          rw [← charMonomial_zero]; exact congrArg (charMonomial K) (Subtype.ext (by simp))
        map_mul' := fun m₁ m₂ => by
          rw [← charMonomial_add]; apply congrArg (charMonomial K); apply Subtype.ext
          change (eM.symm (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)).1 = _
          rw [map_add]; rfl }).comp eT.toAlgEquiv.toAlgHom
  let fwd := (Algebra.TensorProduct.lift toU toT (fun _ _ => .all _ _)).comp
    (coordHopfEquiv act).symm.toAlgHom
  let bwd : ToricRing K hi τ →ₐ[K] act.coordinateHopfAlgebra :=
    AddMonoidAlgebra.lift K act.coordinateHopfAlgebra (dualSemigroup hi τ)
      { toFun := fun u => let u' := Multiplicative.toAdd u
          coordHopfEquiv act ((∏ ρ, Iι (eI ρ) ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat) ⊗ₜ[K]
            eT.symm (Ts (eM (stdPerpProj k r u'.1))))
        map_one' := by
          change coordHopfEquiv act
            ((∏ ρ, Iι (eI ρ) ^ ((0 : (Fin (k + r) → ℤ) →+ ℤ) _).toNat)
              ⊗ₜ[K] eT.symm (Ts (eM (stdPerpProj k r 0)))) = 1
          simp [Ts, ← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
        map_mul' := fun u v => by
          let u' := Multiplicative.toAdd u; let v' := Multiplicative.toAdd v
          change coordHopfEquiv act
              ((∏ ρ, Iι (eI ρ) ^ ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat)
                ⊗ₜ[K] eT.symm (Ts (eM (stdPerpProj k r (u'.1 + v'.1))))) =
              coordHopfEquiv act _ * coordHopfEquiv act _
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, map_add, map_add,
            show Ts (eM (stdPerpProj k r u'.1) + eM (stdPerpProj k r v'.1)) =
              Ts (eM (stdPerpProj k r u'.1)) * Ts (eM (stdPerpProj k r v'.1)) by
                simp [Ts, MonoidAlgebra.single_mul_single, ofAdd_add],
            map_mul, ← Finset.prod_mul_distrib]
          congr 2; exact Finset.prod_congr rfl fun ρ _ => by
            have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ u'.1).mp u'.2 ρ
            have hv0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ v'.1).mp v'.2 ρ
            rw [show ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat =
              (u'.1 (primitiveGenerator hi hτ ρ)).toNat +
                (v'.1 (primitiveGenerator hi hτ ρ)).toNat
              by change (u'.1 _ + v'.1 _).toNat = _; omega, pow_add] }
  have htoU : ∀ j : Fin k, toU (Iι j) = charMonomial K (stdDualRayA k r (eI.symm j)) := fun j => by
    dsimp only [toU, Iι, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [show eU.toAlgEquiv (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
      SymmetricAlgebra.ι K (Fin k → K) (Pi.basisFun K (Fin k) j) by
        rw [Pi.basisFun_apply]; exact eU.apply_symm_apply _]; simp [Pi.basisFun_apply]
  have htoT : ∀ m : Fin r → ℤ, toT (eT.symm (Ts m)) =
      charMonomial K ⟨(eM.symm m).1, conePerpLattice_mem_dualSemigroup (eM.symm m)⟩ := fun m => by
    dsimp only [toT, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [show eT.toAlgEquiv (eT.symm (Ts m)) = Ts m from eT.apply_symm_apply _]; simp [Ts]
  have hbwd : ∀ u, bwd (charMonomial K u) = coordHopfEquiv act
      ((∏ ρ, Iι (eI ρ) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat) ⊗ₜ[K]
        eT.symm (Ts (eM (stdPerpProj k r u.1)))) := fun _ => by simp [bwd, charMonomial_def]
  have hActExt : ∀ {B : Type u} [CommRing B] [Algebra K B]
      (f₁ f₂ : act.coordinateHopfAlgebra →ₐ[K] B),
      (∀ j : Fin k, f₁ (coordHopfEquiv act (Iι j ⊗ₜ[K] 1)) =
        f₂ (coordHopfEquiv act (Iι j ⊗ₜ[K] 1))) →
      (∀ m : Fin r → ℤ, f₁ (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m))) =
        f₂ (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m)))) → f₁ = f₂ := fun f₁ f₂ hU hT =>
    AlgHom.ext fun x => by
      obtain ⟨y, rfl⟩ := (coordHopfEquiv act).surjective x
      have hc : f₁.comp (coordHopfEquiv act).toAlgHom = f₂.comp (coordHopfEquiv act).toAlgHom := by
        apply Algebra.TensorProduct.ext
        · have hUc : (f₁.comp ((coordHopfEquiv act).toAlgHom.comp
                Algebra.TensorProduct.includeLeft)).comp eU.symm.toAlgEquiv.toAlgHom =
              (f₂.comp ((coordHopfEquiv act).toAlgHom.comp
                Algebra.TensorProduct.includeLeft)).comp eU.symm.toAlgEquiv.toAlgHom :=
            SymmetricAlgebra.algHom_ext <| (Pi.basisFun K (Fin k)).ext fun j => by
              simpa [Pi.basisFun_apply, Iι] using hU j
          exact AlgHom.ext fun z => by
            obtain ⟨w, rfl⟩ := eU.symm.surjective z; exact AlgHom.congr_fun hUc w
        · have hTc : (f₁.comp ((coordHopfEquiv act).toAlgHom.comp
                Algebra.TensorProduct.includeRight)).comp eT.symm.toAlgEquiv.toAlgHom =
              (f₂.comp ((coordHopfEquiv act).toAlgHom.comp
                Algebra.TensorProduct.includeRight)).comp eT.symm.toAlgEquiv.toAlgHom :=
            MonoidAlgebra.algHom_ext (fun g => by
              rw [← ofAdd_toAdd g]; simpa [Ts] using hT (Multiplicative.toAdd g)) (by ext)
          exact AlgHom.ext fun z => by
            obtain ⟨w, rfl⟩ := eT.symm.surjective z; exact AlgHom.congr_fun hTc w
      exact AlgHom.congr_fun hc y
  let eG : act.coordinateHopfAlgebra ≃ₐ[K] ToricRing K hi τ := AlgEquiv.ofAlgHom fwd bwd
    (toricRing_algHom_ext fun u => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, hbwd]
      simp only [fwd, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply,
        Algebra.TensorProduct.lift_tmul, map_prod, map_pow, htoU, htoT,
        Equiv.symm_apply_apply, AddEquiv.symm_apply_apply, stdPerpProj_eq_perpPart]
      conv_rhs => rw [dualSemigroup_decompose (stdDualRayA_isDual k r) u]
      rw [charMonomial_add, mul_comm]; congr 1
      have hprod : ∀ s : Finset (ToricRay τ),
          ∏ ρ ∈ s, charMonomial K (stdDualRayA k r ρ) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat =
            charMonomial K (∑ ρ ∈ s, (u.1 (primitiveGenerator hi hτ ρ)).toNat •
              stdDualRayA k r ρ) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [charMonomial_zero]
        | @insert ρ s hρ ih =>
          rw [Finset.prod_insert hρ, Finset.sum_insert hρ, ih, charMonomial_add, charMonomial_nsmul]
      exact hprod Finset.univ)
    (hActExt _ _
      (fun j => by
        change bwd (fwd (coordHopfEquiv act (Iι j ⊗ₜ[K] 1))) = _
        rw [show fwd (coordHopfEquiv act (Iι j ⊗ₜ[K] 1)) =
            charMonomial K (stdDualRayA k r (eI.symm j)) by simp [fwd, htoU],
          hbwd, stdPerpProj_ray, map_zero,
          Finset.prod_eq_single (eI.symm j) (fun _ _ hne => by simp [ha.2 (eI.symm j) _ hne])
            (fun hm => absurd (Finset.mem_univ _) hm), ha.1 _, Int.toNat_one, pow_one,
          Equiv.apply_symm_apply, show Ts 0 = 1 by simp [Ts, MonoidAlgebra.one_def], map_one]
        rfl)
      (fun m => by
        change bwd (fwd (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m)))) = _
        rw [show fwd (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m))) =
            charMonomial K ⟨(eM.symm m).1, conePerpLattice_mem_dualSemigroup (eM.symm m)⟩ by
            simp [fwd, htoT], hbwd, stdPerpProj_mem_perp, AddEquiv.apply_symm_apply,
          Finset.prod_eq_one fun ρ _ => by rw [mem_conePerpLattice_iff.mp (eM.symm m).2 ρ]; simp]
        rfl))
  have heG_ι : ∀ j : Fin k, eG (coordHopfEquiv act (Iι j ⊗ₜ[K] 1)) =
      charMonomial K (stdDualRayA k r (eI.symm j)) := fun j => by simp [eG, fwd, htoU]
  have heG_t : ∀ m : Fin r → ℤ, eG (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m))) =
      charMonomial K ⟨(eM.symm m).1, conePerpLattice_mem_dualSemigroup (eM.symm m)⟩ := fun m => by
    simp [eG, fwd, htoT]
  obtain ⟨hinrL, hinrR⟩ := coordHopf_inr_formulas act
  refine ⟨eG, hActExt _ _ (fun j => ?_) (fun m => ?_), fun m => ?_, fun ρ => ?_⟩
  · have hcomU : Coalgebra.comul (R := K) (Iι j) = Iι j ⊗ₜ[K] 1 + 1 ⊗ₜ[K] Iι j := by
      have h := (LinearMap.congr_fun (CoalgHomClass.map_comp_comul eU.symm)
        (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))).symm
      simp only [LinearMap.comp_apply, SymmetricAlgebra.comul_ι, map_add,
        TensorProduct.map_tmul] at h; simpa [Iι] using h
    change semidirectComulAlgHom K hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)
        (eG (coordHopfEquiv act (Iι j ⊗ₜ[K] 1))) =
      Algebra.TensorProduct.map eG.toAlgHom eG.toAlgHom
        (Coalgebra.comul (R := K) (coordHopfEquiv act (Iι j ⊗ₜ[K] 1)))
    rw [heG_ι, semidirectComulAlgHom_section, coordHopf_comul_tmul_one act (Iι j), hcomU]
    simp only [map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, AlgEquiv.toAlgHom_apply, map_one,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul,
      show act.hom.unop.hom (Iι j) = eT.symm (Ts (χ j)) ⊗ₜ[K] Iι j from hwt j,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.map_tmul, heG_ι, heG_t]
    congr 2; apply congrArg (charMonomial K); apply Subtype.ext
    have hdiff := stdDualRay_diff_perpEquiv k r χ (eI.symm j); rw [Equiv.apply_symm_apply] at hdiff
    exact (congrArg (fun x : conePerpLattice hi hτ => x.1)
      ((AddEquiv.symm_apply_eq eM).mpr hdiff.symm)).symm
  · have hcomT : Coalgebra.comul (R := K) (eT.symm (Ts m)) =
        eT.symm (Ts m) ⊗ₜ[K] eT.symm (Ts m) := by
      have h := (LinearMap.congr_fun (CoalgHomClass.map_comp_comul eT.symm) (Ts m)).symm
      simp only [LinearMap.comp_apply, Ts, MonoidAlgebra.comul_single] at h; exact h
    change semidirectComulAlgHom K hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)
        (eG (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m)))) =
      Algebra.TensorProduct.map eG.toAlgHom eG.toAlgHom
        (Coalgebra.comul (R := K) (coordHopfEquiv act (1 ⊗ₜ[K] eT.symm (Ts m))))
    rw [heG_t, semidirectComulAlgHom_mem_perp, coordHopf_comul_one_tmul act (eT.symm (Ts m)), hcomT]
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply, AlgEquiv.toAlgHom_apply,
      Algebra.TensorProduct.map_tmul, heG_t]
  · change eT (act.coordinateInr.hom (bwd (charMonomial K
      ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩))) = _
    rw [hbwd, stdPerpProj_mem_perp,
      Finset.prod_eq_one fun ρ _ => by rw [mem_conePerpLattice_iff.mp m.2 ρ]; simp,
      hinrR, BialgEquiv.apply_symm_apply]
  · change eT (act.coordinateInr.hom (bwd (charMonomial K (stdDualRayA k r ρ)))) = 0
    rw [hbwd, stdPerpProj_ray, map_zero, show Ts 0 = 1 by simp [Ts, MonoidAlgebra.one_def], map_one,
      Finset.prod_eq_single ρ (fun _ _ hne => by simp [ha.2 ρ _ hne])
        (fun hm => absurd (Finset.mem_univ ρ) hm), ha.1 ρ, Int.toNat_one, pow_one, hinrL,
      show Coalgebra.counit (R := K) (Iι (eI ρ)) = 0 by
        change Coalgebra.counit (R := K) (eU.symm _) = 0
        rw [CoalgHomClass.counit_comp_apply, SymmetricAlgebra.counit_ι], map_zero, map_zero]

/-- Diagonal action of a torus element $t \in \mathbb{T}_N(K)$ as a $K$-algebra endomorphism of
the standard toric ring `ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)`. -/
noncomputable def torusActAlgHom {K : Type*} [CommRing K] {k r : ℕ}
    (t : LatticeTorus K (Fin (k + r) → ℤ)) :
    ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r) →ₐ[K]
      ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r) :=
  AddMonoidAlgebra.lift K _ _
    { toFun := fun g =>
        (t (Multiplicative.ofAdd (Multiplicative.toAdd g).1) : K) •
          charMonomial K (Multiplicative.toAdd g)
      map_one' := by simp [charMonomial_zero]
      map_mul' := fun a b => by
        rw [smul_mul_smul_comm, ← charMonomial_add, ← Units.val_mul, ← map_mul, ← ofAdd_add]
        rfl }

/-- Action of `torusActAlgHom t` on a character monomial `charMonomial K u`. -/
@[simp]
theorem torusActAlgHom_charMonomial {K : Type*} [CommRing K] {k r : ℕ}
    (t : LatticeTorus K (Fin (k + r) → ℤ))
    (u : dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)) :
    torusActAlgHom t (charMonomial K u) =
      (t (Multiplicative.ofAdd u.1) : K) • charMonomial K u := by
  simp [torusActAlgHom, charMonomial_def]

/-- Coefficient formula for the diagonal torus action `torusActAlgHom`. -/
theorem torusActAlgHom_coeff {K : Type*} [CommRing K] {k r : ℕ}
    (t : LatticeTorus K (Fin (k + r) → ℤ))
    (f : ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r))
    (u : dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)) :
    (torusActAlgHom t f).coeff u = (t (Multiplicative.ofAdd u.1) : K) * f.coeff u :=
  toricRing_induction_linear
    (P := fun x => (torusActAlgHom t x).coeff u = (t (Multiplicative.ofAdd u.1) : K) * x.coeff u)
    (by simp) (fun _ _ hx hy => by simp [map_add, hx, hy, mul_add])
    (fun v c => by
      rw [show AddMonoidAlgebra.single v c = c • charMonomial K v by
        simp [charMonomial_def, AddMonoidAlgebra.smul_single], map_smul,
        torusActAlgHom_charMonomial]
      by_cases h : v = u
      · subst h; simp [charMonomial_def, mul_comm]
      · simp [charMonomial_def, Ne.symm h]) f

/-- Every subalgebra of the standard toric ring invariant under `torusActAlgHom` over a field of
characteristic zero is $M$-graded (contains every homogeneous monomial summand of its elements). -/
theorem graded_of_torusAct_invariant {K : Type*} [Field K] [CharZero K] {k r : ℕ}
    (S : Subalgebra K (ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)))
    (hinv : ∀ t : LatticeTorus K (Fin (k + r) → ℤ), ∀ f ∈ S, torusActAlgHom t f ∈ S) :
    ∀ f ∈ S, ∀ u : dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r),
      AddMonoidAlgebra.single u (f.coeff u) ∈ S := by
  classical
  have hrec : ∀ n : ℕ, ∀ f ∈ S, f.coeff.support.card ≤ n →
      ∀ u, AddMonoidAlgebra.single u (f.coeff u) ∈ S := fun n => by
    induction n with
    | zero =>
      intro f _ hcard u
      have hf0 : f.coeff = 0 :=
        Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
      simp [hf0, S.zero_mem]
    | succ n ih =>
      intro f hf hcard u
      by_cases hu : u ∈ f.coeff.support
      · by_cases hex : ∃ u₁ ∈ f.coeff.support, u₁ ≠ u
        · rcases hex with ⟨u₁, hu₁, hne⟩
          have hs : ∃ s : Fin (k + r), u.1 (Pi.single s 1) ≠ u₁.1 (Pi.single s 1) := by
            by_contra hall; push Not at hall; apply hne; apply Subtype.ext
            apply AddMonoidHom.ext; intro v
            have hv : v = ∑ s : Fin (k + r), v s • (Pi.single s (1 : ℤ) : Fin (k + r) → ℤ) :=
              funext fun s => by
                simp only [Finset.sum_apply, zsmul_eq_mul]
                rw [Finset.sum_eq_single s (fun _ _ h => by simp [Pi.single_eq_of_ne h.symm])
                  (fun hm => absurd (Finset.mem_univ s) hm)]; simp
            rw [hv, map_sum, map_sum]
            exact Finset.sum_congr rfl fun s _ => by rw [map_zsmul, map_zsmul, hall s]
          rcases hs with ⟨s, hs⟩
          let u2 : Kˣ := Units.mk0 (2 : K) two_ne_zero
          let t : LatticeTorus K (Fin (k + r) → ℤ) :=
            { toFun := fun g => u2 ^ ((Multiplicative.toAdd g) (Pi.single s 1))
              map_one' := by simp
              map_mul' := fun x y => by
                change u2 ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y)
                  (Pi.single s 1)) = _
                rw [AddMonoidHom.add_apply, zpow_add] }
          have htne :
              (t (Multiplicative.ofAdd u₁.1) : K) ≠ (t (Multiplicative.ofAdd u.1) : K) := by
            intro heq; apply hs; apply sub_eq_zero.mp
            have h1 : u2 ^ (u.1 (Pi.single s 1) - u₁.1 (Pi.single s 1)) = 1 := by
              rw [zpow_sub, mul_inv_eq_one.mpr (Units.ext (by simpa [t] using heq.symm))]
            have hnat : ∀ m : ℕ, u2 ^ (m : ℤ) = 1 → m = 0 := fun m hm => by
              have h2 : 2 ^ m = 1 := Nat.cast_injective
                (by simpa [u2, zpow_natCast] using congrArg Units.val hm :
                  ((2 ^ m : ℕ) : K) = ((1 : ℕ) : K))
              by_contra h0
              have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (Nat.pos_of_ne_zero h0)
              omega
            rcases Int.natAbs_eq (u.1 (Pi.single s 1) - u₁.1 (Pi.single s 1)) with hpos | hneg
            · have := hnat _ (by rwa [← hpos]); omega
            · have := hnat _ (by
                have h := congrArg Inv.inv h1
                rw [inv_one, ← zpow_neg, hneg, neg_neg] at h; exact h)
              omega
          let g := (t (Multiplicative.ofAdd u₁.1) : K) • f - torusActAlgHom t f
          have hgS : g ∈ S := S.sub_mem (S.smul_mem hf _) (hinv t f hf)
          have hsub : g.coeff.support ⊆ f.coeff.support.erase u₁ := fun v hv => by
            rw [Finset.mem_erase]; rw [Finsupp.mem_support_iff] at hv
            refine ⟨fun hv1 => hv ?_, Finsupp.mem_support_iff.mpr fun hf0 => hv ?_⟩
            · subst hv1; simp [g, torusActAlgHom_coeff]
            · simp [g, torusActAlgHom_coeff, hf0]
          have hgcard : g.coeff.support.card ≤ n := by
            have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hu₁] at this; omega
          have hgu := ih g hgS hgcard u
          have hc : g.coeff u = ((t (Multiplicative.ofAdd u₁.1) : K) -
              (t (Multiplicative.ofAdd u.1) : K)) * f.coeff u := by
            simp [g, torusActAlgHom_coeff, sub_mul]
          rw [hc] at hgu
          have hsc := S.smul_mem hgu ((t (Multiplicative.ofAdd u₁.1) : K) -
            (t (Multiplicative.ofAdd u.1) : K))⁻¹
          rwa [AddMonoidAlgebra.smul_single, smul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (sub_ne_zero.mpr htne), one_mul] at hsc
        · push Not at hex
          have hfeq : f = AddMonoidAlgebra.single u (f.coeff u) := by
            ext v; by_cases hv : v = u
            · subst hv; simp
            · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hv]
              by_contra h0; exact hv (hex v (Finsupp.mem_support_iff.mpr h0))
          exact hfeq ▸ hf
      · rw [Finsupp.notMem_support_iff.mp hu]; simp [S.zero_mem]
  exact fun f hf u => hrec f.coeff.support.card f hf le_rfl u

end Papers.arxiv_2510_16638

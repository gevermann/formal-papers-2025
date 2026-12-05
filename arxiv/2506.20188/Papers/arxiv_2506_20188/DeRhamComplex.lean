module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.SobolevSpaces
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Section 2.2 Continuous 3D de Rham Complex

This module formalizes the continuous three-dimensional de Rham cochain complex of Section 2.2
of `arXiv:2506.20188` under standard Lean axioms:
`ℝ ↪ H¹(Ω) →[∇] H(curl, Ω) →[∇×] H(div, Ω) →[∇·] L²(Ω) → 0`.
It endows `H(div, Ω)` and `H(curl, Ω)` with their canonical real vector-space structures, defines
the four `ℝ`-linear complex operators (`constToH13D`, `h1ToHCurl3D`, `hcurl3DToHDiv3D`,
`hdiv3DToL2`), proves all three cochain complex identities (`d_{k+1} ∘ d_k = 0`), proves
injectivity of `constToH13D` on nonempty open domains and exactness at `H¹(Ω)` on preconnected
domains, and establishes surjectivity of `hdiv3DToL2` onto constant functions on bounded domains.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  * Section 2.2 (lines 913–918): the continuous 3D de Rham complex
    `ℝ ↪ H¹ →[∇] H(curl) →[∇×] H(div) →[∇·] L² → 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open MeasureTheory TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Differential Identities (`div ∘ curl = 0` and `curl ∘ grad = 0`) -/

section ClassicalIdentities

/-- Symmetry of mixed second coordinate partial derivatives for smooth scalar functions. -/
theorem partialDeriv_comm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have heq (k : Fin d) : partialDeriv k f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1) :=
    funext fun y ↦ partialDeriv_apply k f y
  rw [partialDeriv_apply, partialDeriv_apply, heq j, heq i]
  exact TauCeti.fderiv_fderiv_apply_comm hf.contDiffAt (by simp)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Classical vector calculus identity `div (curl Ψ) = 0` for smooth 3D vector fields. -/
theorem classicalDiv_classicalCurl3D {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContDiff ℝ ∞ Ψ) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalDiv (classicalCurl3D Ψ) x = 0 := by
  let Ψc (k : Fin 3) : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ Ψ z k
  have hΨc (k : Fin 3) : ContDiff ℝ ∞ (Ψc k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hΨ
  have hr0 : (fun y ↦ classicalCurl3D Ψ y 0) =
      fun y ↦ partialDeriv 1 (Ψc 2) y - partialDeriv 2 (Ψc 1) y :=
    funext fun y ↦ classicalCurl3D_apply_zero Ψ y
  have hr1 : (fun y ↦ classicalCurl3D Ψ y 1) =
      fun y ↦ partialDeriv 2 (Ψc 0) y - partialDeriv 0 (Ψc 2) y :=
    funext fun y ↦ classicalCurl3D_apply_one Ψ y
  have hr2 : (fun y ↦ classicalCurl3D Ψ y 2) =
      fun y ↦ partialDeriv 0 (Ψc 1) y - partialDeriv 1 (Ψc 0) y :=
    funext fun y ↦ classicalCurl3D_apply_two Ψ y
  rw [classicalDiv_apply, Fin.sum_univ_three, hr0, hr1, hr2,
    partialDeriv_sub_eq (Ω := ⊤) 0 (contDiffOn_partialDeriv 1 (hΨc 2).contDiffOn (by simp))
      (contDiffOn_partialDeriv 2 (hΨc 1).contDiffOn (by simp)) trivial,
    partialDeriv_sub_eq (Ω := ⊤) 1 (contDiffOn_partialDeriv 2 (hΨc 0).contDiffOn (by simp))
      (contDiffOn_partialDeriv 0 (hΨc 2).contDiffOn (by simp)) trivial,
    partialDeriv_sub_eq (Ω := ⊤) 2 (contDiffOn_partialDeriv 0 (hΨc 1).contDiffOn (by simp))
      (contDiffOn_partialDeriv 1 (hΨc 0).contDiffOn (by simp)) trivial,
    partialDeriv_comm (hΨc 2) 0 1 x, partialDeriv_comm (hΨc 1) 0 2 x,
    partialDeriv_comm (hΨc 0) 1 2 x]
  ring

/-- Classical vector calculus identity `curl (∇ φ) = 0` for smooth 3D scalar functions. -/
theorem classicalCurl3D_gradient {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3D (∇ φ) x = 0 := by
  have hgrad (k : Fin 3) : (fun y ↦ ∇ φ y k) = partialDeriv k φ :=
    funext fun y ↦ by
      simpa [partialDeriv_apply, inner_gradient_left] using
        (EuclideanSpace.inner_single_left k (1 : ℝ) (∇ φ y)).symm
  ext j; fin_cases j
  · change classicalCurl3D (∇ φ) x 0 = 0
    rw [classicalCurl3D_apply_zero, hgrad 2, hgrad 1, partialDeriv_comm hφ 1 2 x, sub_self]
  · change classicalCurl3D (∇ φ) x 1 = 0
    rw [classicalCurl3D_apply_one, hgrad 0, hgrad 2, partialDeriv_comm hφ 2 0 x, sub_self]
  · change classicalCurl3D (∇ φ) x 2 = 0
    rw [classicalCurl3D_apply_two, hgrad 1, hgrad 0, partialDeriv_comm hφ 0 1 x, sub_self]

end ClassicalIdentities

/-! ### 2. Vector Space Structures on `H(div, Ω)` and `H(curl, Ω)` -/

section VectorSpaceInstances

private lemma integrable_inner_test {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Lp E 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hψ_c : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ (Ω : Set _)) :
    Integrable (fun x ↦ ⟪u x, ψ x⟫_ℝ) volume := by
  have hintOn : IntegrableOn (fun x ↦ ⟪u x, ψ x⟫_ℝ) (Ω : Set _) volume :=
    (Lp.memLp u).integrable_inner
      ((hψ_c.memLp_of_hasCompactSupport (μ := volume) hψ_cs).restrict (Ω : Set _))
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp hintOn
  by_contra hnot; apply hx
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hψ_sub h)]

private lemma integrable_mul_test_lp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : L2Space Ω) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_c : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ (Ω : Set _)) :
    Integrable (fun x ↦ ψ x * g x) volume := by
  simpa [RCLike.inner_apply, mul_comm] using integrable_inner_test g hψ_c hψ_cs hψ_sub

private lemma ae_eq_of_ae_restrict_of_compl_eq_zero {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : f =ᵐ[volume.restrict (Ω : Set _)] g)
    (hf0 : ∀ x ∉ (Ω : Set _), f x = 0) (hg0 : ∀ x ∉ (Ω : Set _), g x = 0) :
    f =ᵐ[volume] g := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp h] with x hx
  by_cases hxΩ : x ∈ (Ω : Set _)
  · exact hx hxΩ
  · rw [hf0 x hxΩ, hg0 x hxΩ]

private lemma grad_test_props {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ∞ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      HasCompactSupport (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      tsupport (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ (Ω : Set _) := by
  have h0 : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := fun x hx ↦ by
    rw [gradient, fderiv_of_notMem_tsupport ℝ hx]; simp
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.contDiff.comp (φ.contDiff.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)),
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ ?_,
    (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans φ.tsupport_subset⟩ <;>
    · by_contra hnot; exact hx (h0 x hnot)

/-- The zero `L²` pair satisfies `HasWeakDivOn`. -/
theorem hasWeakDivOn_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HasWeakDivOn Ω
      ⇑(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _)))
      ⇑(0 : L2Space Ω) := by
  rw [hasWeakDivOn_iff]
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ ?_⟩
  obtain ⟨hgc, hgcs, hgsub⟩ := grad_test_props φ
  have hL : ∫ x, ⟪(0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _))) x,
      ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume = 0 := by
    rw [← l2_inner_memLp_eq (0 : Lp _ 2 _)
      ((hgc.continuous.memLp_of_hasCompactSupport (μ := volume) hgcs).restrict _)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hgsub h))]
    simp
  have hR : ∫ x, (φ : _ → ℝ) x * (0 : L2Space Ω) x ∂volume = 0 := by
    rw [← l2_inner_testFun (0 : L2Space Ω) φ]; simp
  rw [hL, hR, neg_zero]

private lemma hasWeakDivOn_lp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set _))) (g : L2Space Ω)
    (h : ∀ φ : 𝓓(Ω, ℝ),
      (∀ x ∉ (Ω : Set _), ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0) →
      (∀ x ∉ (Ω : Set _), (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0) →
      ContDiff ℝ ∞ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) →
      HasCompactSupport (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) →
      tsupport (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ (Ω : Set _) →
      ∫ x, ⟪u x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume = -∫ x, (φ : _ → ℝ) x * g x ∂volume) :
    HasWeakDivOn Ω ⇑u ⇑g := by
  rw [hasWeakDivOn_iff]
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ ?_⟩
  obtain ⟨hgc, hgcs, hgsub⟩ := grad_test_props φ
  exact h φ (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hgsub h'))
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (φ.tsupport_subset h'))
    hgc hgcs hgsub

/-- `HasWeakDivOn` is closed under addition in `HDivSpace Ω`. -/
theorem hasWeakDivOn_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : HDivSpace Ω) :
    HasWeakDivOn Ω ⇑(u.value + v.value) ⇑(u.div + v.div) :=
  hasWeakDivOn_lp (u.value + v.value) (u.div + v.div)
    fun φ hnot_g hnot_φ hgc hgcs hgsub ↦ by
      have hL : ∫ x, ⟪(u.value + v.value) x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume =
          ∫ x, (⟪u.value x, ∇ (φ : _ → ℝ) x⟫_ℝ + ⟪v.value x, ∇ (φ : _ → ℝ) x⟫_ℝ) ∂volume :=
        integral_congr_ae_restrict_eq_zero
          ((Lp.coeFn_add u.value v.value).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, inner_add_left])
          (fun x hx ↦ by simp [hnot_g x hx]) (fun x hx ↦ by simp [hnot_g x hx])
      have hR : ∫ x, (φ : _ → ℝ) x * (u.div + v.div) x ∂volume =
          ∫ x, ((φ : _ → ℝ) x * u.div x + (φ : _ → ℝ) x * v.div x) ∂volume :=
        integral_congr_ae_restrict_eq_zero
          ((Lp.coeFn_add u.div v.div).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, mul_add])
          (fun x hx ↦ by simp [hnot_φ x hx]) (fun x hx ↦ by simp [hnot_φ x hx])
      rw [hL, hR, integral_add (integrable_inner_test u.value hgc.continuous hgcs hgsub)
          (integrable_inner_test v.value hgc.continuous hgcs hgsub),
        integral_add
          (integrable_mul_test_lp u.div φ.continuous φ.hasCompactSupport φ.tsupport_subset)
          (integrable_mul_test_lp v.div φ.continuous φ.hasCompactSupport φ.tsupport_subset),
        (hasWeakDivOn_iff.mp u.hasWeakDivOn).2.2 φ, (hasWeakDivOn_iff.mp v.hasWeakDivOn).2.2 φ]
      ring

/-- `HasWeakDivOn` is closed under negation in `HDivSpace Ω`. -/
theorem hasWeakDivOn_neg {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : HDivSpace Ω) : HasWeakDivOn Ω ⇑(-u.value) ⇑(-u.div) :=
  hasWeakDivOn_lp (-u.value) (-u.div) fun φ hnot_g hnot_φ _ _ _ ↦ by
    have hL : ∫ x, ⟪(-u.value) x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume =
        ∫ x, -⟪u.value x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_neg u.value).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.neg_apply, inner_neg_left])
        (fun x hx ↦ by simp [hnot_g x hx]) (fun x hx ↦ by simp [hnot_g x hx])
    have hR : ∫ x, (φ : _ → ℝ) x * (-u.div) x ∂volume =
        ∫ x, -((φ : _ → ℝ) x * u.div x) ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_neg u.div).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.neg_apply, mul_neg])
        (fun x hx ↦ by simp [hnot_φ x hx]) (fun x hx ↦ by simp [hnot_φ x hx])
    rw [hL, hR, integral_neg, integral_neg, (hasWeakDivOn_iff.mp u.hasWeakDivOn).2.2 φ]

/-- `HasWeakDivOn` is closed under scalar multiplication in `HDivSpace Ω`. -/
theorem hasWeakDivOn_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : HDivSpace Ω) : HasWeakDivOn Ω ⇑(c • u.value) ⇑(c • u.div) :=
  hasWeakDivOn_lp (c • u.value) (c • u.div) fun φ hnot_g hnot_φ _ _ _ ↦ by
    have hL : ∫ x, ⟪(c • u.value) x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume =
        ∫ x, c * ⟪u.value x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_smul c u.value).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real])
        (fun x hx ↦ by simp [hnot_g x hx]) (fun x hx ↦ by simp [hnot_g x hx])
    have hR : ∫ x, (φ : _ → ℝ) x * (c • u.div) x ∂volume =
        ∫ x, c * ((φ : _ → ℝ) x * u.div x) ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_smul c u.div).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]; ring)
        (fun x hx ↦ by simp [hnot_φ x hx]) (fun x hx ↦ by simp [hnot_φ x hx])
    rw [hL, hR, integral_const_mul, integral_const_mul, (hasWeakDivOn_iff.mp u.hasWeakDivOn).2.2 φ]
    ring

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Zero (HDivSpace Ω) where
  zero := ⟨0, 0, hasWeakDivOn_zero Ω⟩

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Add (HDivSpace Ω) where
  add u v := ⟨u.value + v.value, u.div + v.div, hasWeakDivOn_add u v⟩

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Neg (HDivSpace Ω) where
  neg u := ⟨-u.value, -u.div, hasWeakDivOn_neg u⟩

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Sub (HDivSpace Ω) where
  sub u v := u + -v

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SMul ℝ (HDivSpace Ω) where
  smul c u := ⟨c • u.value, c • u.div, hasWeakDivOn_smul c u⟩

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    AddCommGroup (HDivSpace Ω) where
  add_assoc _ _ _ := HDivSpace.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := HDivSpace.ext (zero_add _) (zero_add _)
  add_zero _ := HDivSpace.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := HDivSpace.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := rfl
  add_comm _ _ := HDivSpace.ext (add_comm _ _) (add_comm _ _)

noncomputable instance {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Module ℝ (HDivSpace Ω) where
  one_smul _ := HDivSpace.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := HDivSpace.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := HDivSpace.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := HDivSpace.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := HDivSpace.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := HDivSpace.ext (zero_smul _ _) (zero_smul _ _)

/-- The zero `L²` vector pair satisfies `HasWeakCurl3DOn`. -/
theorem hasWeakCurl3DOn_zero (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HasWeakCurl3DOn Ω
      ⇑(0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _)))
      ⇑(0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _))) := by
  rw [hasWeakCurl3DOn_iff]
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ ↦ ?_⟩
  have hL : ∫ x, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _))) x,
      classicalCurl3D Φ x⟫_ℝ ∂volume = 0 := by
    rw [← l2_inner_memLp_eq (0 : Lp _ 2 _)
      (((contDiff_classicalCurl3D Φ.contDiff).continuous.memLp_of_hasCompactSupport
        (μ := volume) (hasCompactSupport_classicalCurl3D Φ.hasCompactSupport)).restrict _)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
        hx (Φ.tsupport_subset (tsupport_classicalCurl3D_subset Φ h)))]
    simp
  have hR : ∫ x, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _))) x,
      Φ x⟫_ℝ ∂volume = 0 := by
    rw [← l2_inner_memLp_eq (0 : Lp _ 2 _)
      ((Φ.continuous.memLp_of_hasCompactSupport (μ := volume) Φ.hasCompactSupport).restrict _)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (Φ.tsupport_subset h))]
    simp
  rw [hL, hR]

private lemma hasWeakCurl3DOn_lp {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (u w : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _)))
    (h : ∀ Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3)),
      (∀ x ∉ (Ω : Set _), classicalCurl3D Φ x = 0) →
      (∀ x ∉ (Ω : Set _), (Φ : _ → _) x = 0) →
      Continuous (classicalCurl3D Φ) → HasCompactSupport (classicalCurl3D Φ) →
      tsupport (classicalCurl3D Φ) ⊆ (Ω : Set _) →
      ∫ x, ⟪u x, classicalCurl3D Φ x⟫_ℝ ∂volume = ∫ x, ⟪w x, Φ x⟫_ℝ ∂volume) :
    HasWeakCurl3DOn Ω ⇑u ⇑w := by
  rw [hasWeakCurl3DOn_iff]
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ ↦ ?_⟩
  have hcsub := (tsupport_classicalCurl3D_subset Φ).trans Φ.tsupport_subset
  exact h Φ (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hcsub h'))
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hx (Φ.tsupport_subset h'))
    (contDiff_classicalCurl3D Φ.contDiff).continuous
    (hasCompactSupport_classicalCurl3D Φ.hasCompactSupport) hcsub

/-- `HasWeakCurl3DOn` is closed under addition in `HCurl3DSpace Ω`. -/
theorem hasWeakCurl3DOn_add {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (u v : HCurl3DSpace Ω) :
    HasWeakCurl3DOn Ω ⇑(u.value + v.value) ⇑(u.curl + v.curl) :=
  hasWeakCurl3DOn_lp (u.value + v.value) (u.curl + v.curl)
    fun Φ hnot_c hnot_Φ hcc hccs hcsub ↦ by
      have hL : ∫ x, ⟪(u.value + v.value) x, classicalCurl3D Φ x⟫_ℝ ∂volume =
          ∫ x, (⟪u.value x, classicalCurl3D Φ x⟫_ℝ + ⟪v.value x, classicalCurl3D Φ x⟫_ℝ) ∂volume :=
        integral_congr_ae_restrict_eq_zero
          ((Lp.coeFn_add u.value v.value).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, inner_add_left])
          (fun x hx ↦ by simp [hnot_c x hx]) (fun x hx ↦ by simp [hnot_c x hx])
      have hR : ∫ x, ⟪(u.curl + v.curl) x, Φ x⟫_ℝ ∂volume =
          ∫ x, (⟪u.curl x, Φ x⟫_ℝ + ⟪v.curl x, Φ x⟫_ℝ) ∂volume :=
        integral_congr_ae_restrict_eq_zero
          ((Lp.coeFn_add u.curl v.curl).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, inner_add_left])
          (fun x hx ↦ by simp [hnot_Φ x hx]) (fun x hx ↦ by simp [hnot_Φ x hx])
      rw [hL, hR, integral_add (integrable_inner_test u.value hcc hccs hcsub)
          (integrable_inner_test v.value hcc hccs hcsub),
        integral_add
          (integrable_inner_test u.curl Φ.continuous Φ.hasCompactSupport Φ.tsupport_subset)
          (integrable_inner_test v.curl Φ.continuous Φ.hasCompactSupport Φ.tsupport_subset),
        (hasWeakCurl3DOn_iff.mp u.hasWeakCurl3DOn).2.2 Φ,
        (hasWeakCurl3DOn_iff.mp v.hasWeakCurl3DOn).2.2 Φ]

/-- `HasWeakCurl3DOn` is closed under negation in `HCurl3DSpace Ω`. -/
theorem hasWeakCurl3DOn_neg {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (u : HCurl3DSpace Ω) : HasWeakCurl3DOn Ω ⇑(-u.value) ⇑(-u.curl) :=
  hasWeakCurl3DOn_lp (-u.value) (-u.curl) fun Φ hnot_c hnot_Φ _ _ _ ↦ by
    have hL : ∫ x, ⟪(-u.value) x, classicalCurl3D Φ x⟫_ℝ ∂volume =
        ∫ x, -⟪u.value x, classicalCurl3D Φ x⟫_ℝ ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_neg u.value).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.neg_apply, inner_neg_left])
        (fun x hx ↦ by simp [hnot_c x hx]) (fun x hx ↦ by simp [hnot_c x hx])
    have hR : ∫ x, ⟪(-u.curl) x, Φ x⟫_ℝ ∂volume =
        ∫ x, -⟪u.curl x, Φ x⟫_ℝ ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_neg u.curl).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.neg_apply, inner_neg_left])
        (fun x hx ↦ by simp [hnot_Φ x hx]) (fun x hx ↦ by simp [hnot_Φ x hx])
    rw [hL, hR, integral_neg, integral_neg, (hasWeakCurl3DOn_iff.mp u.hasWeakCurl3DOn).2.2 Φ]

/-- `HasWeakCurl3DOn` is closed under scalar multiplication in `HCurl3DSpace Ω`. -/
theorem hasWeakCurl3DOn_smul {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (c : ℝ) (u : HCurl3DSpace Ω) : HasWeakCurl3DOn Ω ⇑(c • u.value) ⇑(c • u.curl) :=
  hasWeakCurl3DOn_lp (c • u.value) (c • u.curl) fun Φ hnot_c hnot_Φ _ _ _ ↦ by
    have hL : ∫ x, ⟪(c • u.value) x, classicalCurl3D Φ x⟫_ℝ ∂volume =
        ∫ x, c * ⟪u.value x, classicalCurl3D Φ x⟫_ℝ ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_smul c u.value).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real])
        (fun x hx ↦ by simp [hnot_c x hx]) (fun x hx ↦ by simp [hnot_c x hx])
    have hR : ∫ x, ⟪(c • u.curl) x, Φ x⟫_ℝ ∂volume =
        ∫ x, c * ⟪u.curl x, Φ x⟫_ℝ ∂volume :=
      integral_congr_ae_restrict_eq_zero
        ((Lp.coeFn_smul c u.curl).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real])
        (fun x hx ↦ by simp [hnot_Φ x hx]) (fun x hx ↦ by simp [hnot_Φ x hx])
    rw [hL, hR, integral_const_mul, integral_const_mul,
      (hasWeakCurl3DOn_iff.mp u.hasWeakCurl3DOn).2.2 Φ]

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : Zero (HCurl3DSpace Ω) where
  zero := ⟨0, 0, hasWeakCurl3DOn_zero Ω⟩

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : Add (HCurl3DSpace Ω) where
  add u v := ⟨u.value + v.value, u.curl + v.curl, hasWeakCurl3DOn_add u v⟩

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : Neg (HCurl3DSpace Ω) where
  neg u := ⟨-u.value, -u.curl, hasWeakCurl3DOn_neg u⟩

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : Sub (HCurl3DSpace Ω) where
  sub u v := u + -v

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    SMul ℝ (HCurl3DSpace Ω) where
  smul c u := ⟨c • u.value, c • u.curl, hasWeakCurl3DOn_smul c u⟩

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    AddCommGroup (HCurl3DSpace Ω) where
  add_assoc _ _ _ := HCurl3DSpace.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := HCurl3DSpace.ext (zero_add _) (zero_add _)
  add_zero _ := HCurl3DSpace.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := HCurl3DSpace.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := rfl
  add_comm _ _ := HCurl3DSpace.ext (add_comm _ _) (add_comm _ _)

noncomputable instance (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    Module ℝ (HCurl3DSpace Ω) where
  one_smul _ := HCurl3DSpace.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := HCurl3DSpace.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := HCurl3DSpace.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := HCurl3DSpace.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := HCurl3DSpace.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := HCurl3DSpace.ext (zero_smul _ _) (zero_smul _ _)

end VectorSpaceInstances

/-! ### 3. The 3D Continuous de Rham Complex (`ℝ ↪ H¹ →[∇] H(curl) →[∇×] H(div) →[∇·] L² → 0`) -/

section ContinuousComplex

/-- A bounded open set `Ω ⊆ ℝ^d` has finite Lebesgue measure. -/
theorem isFiniteMeasure_restrict_of_isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

/-- Constant embedding `ℝ →ₗ[ℝ] H¹(Ω)` on an open domain `Ω ⊆ ℝ³` of finite measure
(`main.tex:917`). -/
noncomputable def constToH13D (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))] :
    ℝ →ₗ[ℝ] H1Space Ω where
  toFun c := TauCeti.W1p.const c
  map_add' c₁ c₂ := TauCeti.W1p.ext
    (by
      rw [Lp.ext_iff]
      have h2 := TauCeti.W1p.value_add_ae
        (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := 2) c₁)
        (TauCeti.W1p.const c₂)
      simp only [TauCeti.W1p.value_const] at h2 ⊢
      have h1 := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (c₁ + c₂)
      have h3 := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c₁
      have h4 := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c₂
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
      rw [hx1, hx2, Pi.add_apply, hx3, hx4]; rfl)
    (by simp [TauCeti.W1p.gradient_const, TauCeti.W1p.gradient_add])
  map_smul' a c := TauCeti.W1p.ext
    (by
      rw [RingHom.id_apply, Lp.ext_iff]
      have h2 := TauCeti.W1p.value_smul_ae a
        (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := 2) c)
      simp only [TauCeti.W1p.value_const] at h2 ⊢
      have h1 := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (a • c)
      have h3 := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]; rfl)
    (by
      rw [RingHom.id_apply, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
        map_smul]
      simp [TauCeti.W1p.gradient_const])

/-- Injectivity of `constToH13D Ω : ℝ →ₗ[ℝ] H¹(Ω)` on any nonempty open domain `Ω ⊆ ℝ³`. -/
theorem injective_constToH13D (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))]
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    Function.Injective (constToH13D Ω) := by
  intro c₁ c₂ h
  have h0 := congrArg TauCeti.W1p.value h
  dsimp only [constToH13D, LinearMap.coe_mk, AddHom.coe_mk] at h0
  rw [Lp.ext_iff, TauCeti.W1p.value_const, TauCeti.W1p.value_const] at h0
  have hint1 : ∫ x,
      (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c₁ : _ → ℝ) x
      ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))) =
      (volume (Ω : Set (EuclideanSpace ℝ (Fin 3)))).toReal * c₁ := by
    rw [integral_congr_ae (Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c₁)]
    dsimp only [Function.const]
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
  have hint2 : ∫ x,
      (Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c₂ : _ → ℝ) x
      ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))) =
      (volume (Ω : Set (EuclideanSpace ℝ (Fin 3)))).toReal * c₂ := by
    rw [integral_congr_ae (Lp.coeFn_const 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c₂)]
    dsimp only [Function.const]
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
  have hint_eq := integral_congr_ae h0
  rw [hint1, hint2] at hint_eq
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_lt_top (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) Set.univ
  exact mul_left_cancel₀
    (ENNReal.toReal_pos (Ω.isOpen.measure_ne_zero volume hne) hfin.ne).ne' hint_eq

/-- Every `H¹(Ω)` weak gradient has vanishing weak 3D curl. -/
theorem hasWeakCurl3DOn_gradient {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (u : H1Space Ω) :
    HasWeakCurl3DOn Ω (TauCeti.W1p.gradient u)
      (0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _))) := by
  rw [hasWeakCurl3DOn_iff]
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun Φ ↦ ?_⟩
  have hR : ∫ x, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set _))) x,
      Φ x⟫_ℝ ∂volume = 0 := by
    rw [← l2_inner_memLp_eq (0 : Lp _ 2 _)
      ((Φ.continuous.memLp_of_hasCompactSupport (μ := volume) Φ.hasCompactSupport).restrict _)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (Φ.tsupport_subset h))]
    simp
  rw [hR]
  let ψ (i : Fin 3) : 𝓓(Ω, ℝ) :=
    ⟨fun x ↦ classicalCurl3D Φ x i,
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_classicalCurl3D Φ.contDiff),
      (hasCompactSupport_classicalCurl3D Φ.hasCompactSupport).comp_left
        (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (by simp),
      (tsupport_comp_proj_subset i _).trans ((tsupport_classicalCurl3D_subset Φ).trans
        Φ.tsupport_subset)⟩
  have hw_i (i : Fin 3) :
      ∫ x, partialDeriv i (fun y ↦ classicalCurl3D Φ y i) x * (TauCeti.W1p.value u) x ∂volume =
        -∫ x, classicalCurl3D Φ x i * (TauCeti.W1p.gradient u) x i ∂volume := by
    have h0 := ((TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn
      (EuclideanSpace.single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)
    have hL_eq : (fun x ↦ lineDeriv ℝ (ψ i : _ → ℝ) x (EuclideanSpace.single i 1) •
        (TauCeti.W1p.value u) x) =
        fun x ↦ partialDeriv i (fun y ↦ classicalCurl3D Φ y i) x *
          (TauCeti.W1p.value u) x := by
      ext x
      rw [smul_eq_mul, ((ψ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        partialDeriv_apply]
      rfl
    have hR_eq : (fun x ↦ (ψ i : _ → ℝ) x •
        innerSL ℝ ((TauCeti.W1p.gradient u) x) (EuclideanSpace.single i 1)) =
        fun x ↦ classicalCurl3D Φ x i * (TauCeti.W1p.gradient u) x i := by
      ext x
      rw [smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right]
      simp only [starRingEnd_apply, star_trivial, one_mul]; rfl
    rwa [hL_eq, hR_eq] at h0
  have hint_i (i : Fin 3) : Integrable
      (fun x ↦ partialDeriv i (fun y ↦ classicalCurl3D Φ y i) x * (TauCeti.W1p.value u) x)
      volume := by
    have hpeq : partialDeriv i (ψ i : _ → ℝ) =
        fun y ↦ fderiv ℝ (ψ i : _ → ℝ) y (EuclideanSpace.single i 1) :=
      funext fun y ↦ partialDeriv_apply i _ y
    have hcd : ContDiff ℝ ∞ (partialDeriv i (ψ i : _ → ℝ)) := by
      rw [hpeq]
      exact ((ψ i).contDiff.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
    have hcs : HasCompactSupport (partialDeriv i (ψ i : _ → ℝ)) := by
      rw [hpeq]
      exact (ψ i).hasCompactSupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hsub : tsupport (partialDeriv i (ψ i : _ → ℝ)) ⊆ (Ω : Set _) :=
      (closure_minimal (fun _ hx ↦ by
        by_contra h; exact hx (by rw [partialDeriv_apply, fderiv_of_notMem_tsupport ℝ h]; simp))
        (isClosed_tsupport _)).trans (ψ i).tsupport_subset
    exact integrable_mul_test_lp (TauCeti.W1p.value u) hcd.continuous hcs hsub
  have hsum_zero : ∑ i : Fin 3,
      ∫ x, partialDeriv i (fun y ↦ classicalCurl3D Φ y i) x * (TauCeti.W1p.value u) x ∂volume =
      0 := by
    rw [← integral_finset_sum_fun Finset.univ fun i _ ↦ hint_i i]
    have hpt : (fun x ↦ ∑ i : Fin 3,
        partialDeriv i (fun y ↦ classicalCurl3D Φ y i) x * (TauCeti.W1p.value u) x) =
        fun _ ↦ 0 := by
      ext x
      rw [← Finset.sum_mul, ← classicalDiv_apply, classicalDiv_classicalCurl3D Φ.contDiff x,
        zero_mul]
    rw [hpt, integral_zero]
  have hinner : (fun x ↦ ⟪(TauCeti.W1p.gradient u) x, classicalCurl3D Φ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, classicalCurl3D Φ x i * (TauCeti.W1p.gradient u) x i := by
    ext x; rw [real_inner_comm, PiLp.inner_apply]; simp [mul_comm]
  have hint_r (i : Fin 3) :
      Integrable (fun x ↦ classicalCurl3D Φ x i * (TauCeti.W1p.gradient u) x i) volume := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient u))
    refine (integrable_mul_test_lp hproj.toLp (ψ i).continuous (ψ i).hasCompactSupport
      (ψ i).tsupport_subset).congr (ae_eq_of_ae_restrict_of_compl_eq_zero Ω ?_ ?_ ?_)
    · filter_upwards [hproj.coeFn_toLp] with x hx
      dsimp only [ψ] at hx ⊢
      rw [hx]; rfl
    · intro x hx
      have h0 : (ψ i : _ → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := (ψ i : _ → ℝ))
          fun h ↦ hx ((ψ i).tsupport_subset h)
      rw [h0, zero_mul]
    · intro x hx
      have h0 : classicalCurl3D Φ x i = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ classicalCurl3D Φ y i)
          fun h ↦ hx ((ψ i).tsupport_subset h)
      rw [h0, zero_mul]
  rw [hinner, integral_finset_sum_fun Finset.univ fun i _ ↦ hint_r i]
  have hneg : ∑ i : Fin 3,
      ∫ x, classicalCurl3D Φ x i * (TauCeti.W1p.gradient u) x i ∂volume = 0 := by
    have h1 : -(∑ i : Fin 3,
        ∫ x, classicalCurl3D Φ x i * (TauCeti.W1p.gradient u) x i ∂volume) = 0 := by
      rw [← Finset.sum_neg_distrib]
      simpa only [hw_i] using hsum_zero
    linarith
  exact hneg

/-- The gradient operator `∇ : H¹(Ω) →ₗ[ℝ] H(curl, Ω)` in the 3D de Rham complex
(`main.tex:917`). -/
noncomputable def h1ToHCurl3D (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    H1Space Ω →ₗ[ℝ] HCurl3DSpace Ω where
  toFun u := ⟨TauCeti.W1p.gradient u, 0, hasWeakCurl3DOn_gradient u⟩
  map_add' u v := HCurl3DSpace.ext (TauCeti.W1p.gradient_add u v) (add_zero 0).symm
  map_smul' c u := HCurl3DSpace.ext
    (by
      change TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul])
    (smul_zero c).symm

/-- Every `H(curl, Ω)` weak curl has vanishing weak divergence. -/
theorem hasWeakDivOn_curl {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (u : HCurl3DSpace Ω) :
    HasWeakDivOn Ω u.curl (0 : L2Space Ω) := by
  rw [hasWeakDivOn_iff]
  refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ ?_⟩
  obtain ⟨hgc, hgcs, hgsub⟩ := grad_test_props φ
  let Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 3)) := ⟨∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ), hgc, hgcs, hgsub⟩
  have h1 := (hasWeakCurl3DOn_iff.mp u.hasWeakCurl3DOn).2.2 Φ
  have hcurl0 : (fun x ↦ ⟪u.value x, classicalCurl3D Φ x⟫_ℝ) = fun _ ↦ 0 := by
    ext x
    change ⟪u.value x, classicalCurl3D (∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)) x⟫_ℝ = 0
    rw [classicalCurl3D_gradient φ.contDiff x, inner_zero_right]
  rw [hcurl0, integral_zero] at h1
  have hR : ∫ x, (φ : _ → ℝ) x * (0 : L2Space Ω) x ∂volume = 0 := by
    rw [← l2_inner_testFun (0 : L2Space Ω) φ]; simp
  rw [hR, neg_zero]
  exact h1.symm

/-- The curl operator `∇× : H(curl, Ω) →ₗ[ℝ] H(div, Ω)` in the 3D de Rham complex
(`main.tex:917`). -/
noncomputable def hcurl3DToHDiv3D (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HCurl3DSpace Ω →ₗ[ℝ] HDivSpace Ω where
  toFun u := ⟨u.curl, 0, hasWeakDivOn_curl u⟩
  map_add' _ _ := HDivSpace.ext rfl (add_zero 0).symm
  map_smul' c _ := HDivSpace.ext rfl (smul_zero c).symm

/-- The divergence operator `∇· : H(div, Ω) →ₗ[ℝ] L²(Ω)` in the 3D de Rham complex
(`main.tex:917`). -/
noncomputable def hdiv3DToL2 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    HDivSpace Ω →ₗ[ℝ] L2Space Ω where
  toFun u := u.div
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complex property `∇ ∘ const = 0`: constant functions have zero weak gradient. -/
theorem h1ToHCurl3D_comp_constToH13D (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))] :
    (h1ToHCurl3D Ω).comp (constToH13D Ω) = 0 :=
  LinearMap.ext fun c ↦ HCurl3DSpace.ext (TauCeti.W1p.gradient_const c) rfl

/-- Complex property `∇× ∘ ∇ = 0`: every `H¹(Ω)` gradient is weakly curl-free. -/
theorem hcurl3DToHDiv3D_comp_h1ToHCurl3D (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    (hcurl3DToHDiv3D Ω).comp (h1ToHCurl3D Ω) = 0 :=
  LinearMap.ext fun _ ↦ HDivSpace.ext rfl rfl

/-- Complex property `∇· ∘ ∇× = 0`: every `H(curl, Ω)` curl is weakly divergence-free. -/
theorem hdiv3DToL2_comp_hcurl3DToHDiv3D (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    (hdiv3DToL2 Ω).comp (hcurl3DToHDiv3D Ω) = 0 :=
  LinearMap.ext fun _ ↦ rfl

/-- Exactness of the 3D de Rham complex at `H¹(Ω)` on any preconnected open domain `Ω ⊆ ℝ³`:
`range (constToH13D Ω) = ker (h1ToHCurl3D Ω)`. -/
theorem range_constToH13D_eq_ker_h1ToHCurl3D (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))]
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    LinearMap.range (constToH13D Ω) = LinearMap.ker (h1ToHCurl3D Ω) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    exact DFunLike.congr_fun (h1ToHCurl3D_comp_constToH13D Ω) c
  · intro u hu
    rw [LinearMap.mem_ker] at hu
    have hgrad : TauCeti.W1p.gradient u = 0 := congrArg HCurl3DSpace.value hu
    obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
    refine ⟨c, TauCeti.W1p.ext_value ?_⟩
    dsimp only [constToH13D, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.ext_iff, TauCeti.W1p.value_const]
    have hconst := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c
    filter_upwards [hconst, hc] with x h1 h2
    exact h1.trans h2.symm

/-- On any bounded open domain `Ω ⊆ ℝ³`, every constant function in `L²(Ω)` lies in the range
of `hdiv3DToL2 Ω : H(div, Ω) →ₗ[ℝ] L²(Ω)`. -/
theorem const_mem_range_hdiv3DToL2 (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (c : ℝ) :
    Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c ∈
      LinearMap.range (hdiv3DToL2 Ω) := by
  let ufun : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ (c / 3) • x
  have hu_cd : ContDiff ℝ ∞ ufun := (contDiff_const (c := c / 3)).smul contDiff_id
  have hu_memLp : MemLp ufun 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    hu_cd.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure 2
  have hdiv_eq : classicalDiv ufun = fun _ ↦ c := by
    ext x; rw [classicalDiv_apply, Fin.sum_univ_three]
    have hp (i : Fin 3) : partialDeriv i (fun y : EuclideanSpace ℝ (Fin 3) ↦ ufun y i) x =
        c / 3 := by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        (c / 3) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
      have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ufun y i) = L := by
        ext y; simp [ufun, L]
      rw [hlin, partialDeriv_apply, L.hasFDerivAt.fderiv]
      simp [L]
    rw [hp 0, hp 1, hp 2]; ring
  have hdiv_memLp : MemLp (classicalDiv ufun) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [hdiv_eq]; exact memLp_const c
  have hw := hasWeakDivOn_of_contDiffOn (Ω := Ω) (hu_cd.contDiffOn.of_le (by simp))
  have hw_lp : HasWeakDivOn Ω (hu_memLp.toLp ufun) (hdiv_memLp.toLp (classicalDiv ufun)) := by
    rw [hasWeakDivOn_iff]
    refine ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ ?_⟩
    rw [integral_congr_ae_of_testZero hu_memLp (fun v x ↦ ⟪v, ∇ (φ : _ → ℝ) x⟫_ℝ)
        (fun _ x hx ↦ by
          rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (φ.tsupport_subset h)]; simp),
      (hasWeakDivOn_iff.mp hw).2.2 φ,
      ← integral_congr_ae_of_testZero hdiv_memLp (fun v x ↦ (φ : _ → ℝ) x * v)
        (fun _ x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)])]
  refine ⟨⟨hu_memLp.toLp ufun, hdiv_memLp.toLp (classicalDiv ufun), hw_lp⟩, ?_⟩
  change hdiv_memLp.toLp (classicalDiv ufun) = _
  rw [Lp.ext_iff]
  have hconst := Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) c
  filter_upwards [hdiv_memLp.coeFn_toLp, hconst] with x h1 h2
  rw [h1, h2, hdiv_eq]; rfl

end ContinuousComplex

end Papers.arxiv_2506_20188

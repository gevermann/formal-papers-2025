module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Cao, "Modules determined by their
   Newton polytopes", arXiv:2501.07310, https://arxiv.org/abs/2501.07310, DOI:
   https://doi.org/10.1016/j.jpaa.2026.108310. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07310.Defs
public import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.A2.Basic
public import TauCeti.RingTheory.Semisimple.BasicAlgebra

import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RepresentationTheory.Quiver.Preprojective.Opposite

/-!
# Example: The Preprojective Algebra of Type $A_2$

Formalizes Example `\ref{ex:A2}` and its continuation over any field `K` inside
`namespace Papers.arxiv_2501_07310`: $\Pi = \Pi_K(A_2)$ and $\Pi^{\mathrm{op}}$ are
finite-dimensional and basic, $S_1, S_2$ form an exhaustive pairwise non-isomorphic simple family,
and $P_1, P_2$ fit into short exact sequences $0 \to S_2 \to P_1 \to S_1 \to 0$ and
$0 \to S_1 \to P_2 \to S_2 \to 0$. Hence $\underline{\dim}(P_1) = (1, 1) = \underline{\dim}(P_2)$
while $P_1 \not\cong P_2$, $\mathcal{N}(P_1) = \mathrm{conv}\{(1, 1), (1, 0), (0, 0)\} \neq
\mathrm{conv}\{(1, 1), (0, 1), (0, 0)\} = \mathcal{N}(P_2)$, and $P_1, P_2$ are bricks,
indecomposable, $\tau$-rigid, and left finite.

## Main declarations

* `Papers.arxiv_2501_07310.instFiniteDimensionalPreprojectiveAlgebraA2Op`,
  `Papers.arxiv_2501_07310.isBasic_preprojectiveAlgebra_A2`,
  `Papers.arxiv_2501_07310.isBasic_op_preprojectiveAlgebra_A2`.
* `Papers.arxiv_2501_07310.preprojA2SimpleOne`, `Papers.arxiv_2501_07310.preprojA2SimpleTwo`,
  `Papers.arxiv_2501_07310.preprojA2SimpleFamily`,
  `Papers.arxiv_2501_07310.preprojA2SimpleOne_not_iso_two`,
  `Papers.arxiv_2501_07310.preprojA2SimpleFamily_exhaustive`,
  `Papers.arxiv_2501_07310.finrank_preprojA2Simple`.
* `Papers.arxiv_2501_07310.preprojA2ProjOne`, `Papers.arxiv_2501_07310.preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.finrank_preprojA2Proj`,
  `Papers.arxiv_2501_07310.preprojA2ProjCoverOne`,
  `Papers.arxiv_2501_07310.preprojA2ProjCoverTwo`,
  `Papers.arxiv_2501_07310.preprojA2ProjOneShortComplex`,
  `Papers.arxiv_2501_07310.preprojA2ProjTwoShortComplex`,
  `Papers.arxiv_2501_07310.preprojA2ProjOne_shortExact`,
  `Papers.arxiv_2501_07310.preprojA2ProjTwo_shortExact`,
  `Papers.arxiv_2501_07310.isProjectiveCover_preprojA2ProjCoverOne`,
  `Papers.arxiv_2501_07310.isProjectiveCover_preprojA2ProjCoverTwo`.
* `Papers.arxiv_2501_07310.isBrick_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.isBrick_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.indecomposable_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.indecomposable_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.isTauRigid_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.isTauRigid_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.isLeftFiniteModule_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.isLeftFiniteModule_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.preprojA2ProjOne_not_iso_two`.
* `Papers.arxiv_2501_07310.dimVector_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.dimVector_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.dimVector_preprojA2ProjOne_eq_two`,
  `Papers.arxiv_2501_07310.quotientDimVectors_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.quotientDimVectors_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.newtonPolytope_preprojA2ProjOne`,
  `Papers.arxiv_2501_07310.newtonPolytope_preprojA2ProjTwo`,
  `Papers.arxiv_2501_07310.newtonPolytope_preprojA2ProjOne_ne_two`.

## Source correspondence

* `main.tex`: Example `\ref{ex:A2}` (lines 200–212) and
  continuation (line 222).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_07310

open CategoryTheory CategoryTheory.Limits ModuleCat MulOpposite PaperLib.ModuleCat TauCeti
open scoped ModuleCat ZeroObject

universe u

/-! ### 1. Algebra Structure and Basis Helpers -/
section Algebra

/-- The opposite of the `A₂` preprojective algebra is finite-dimensional over `K`. -/
noncomputable scoped instance instFiniteDimensionalPreprojectiveAlgebraA2Op (K : Type u) [Field K] :
    FiniteDimensional K (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv K).finiteDimensional

/-- The `A₂` preprojective algebra is basic over every field `K`. -/
theorem isBasic_preprojectiveAlgebra_A2 (K : Type u) [Field K] :
    TauCeti.IsBasic (preprojectiveAlgebra K preprojectiveA2Quiver) :=
  (preprojectiveAlgebraEquivA2 K).toRingEquiv.isBasic_iff.mpr
    (isAdmissibleIdeal_arrowIdeal_pow K
      (_root_.Quiver.Symmetrify preprojectiveA2Quiver) (le_refl 2)).isBasic

/-- The opposite of the `A₂` preprojective algebra is basic over every field `K`. -/
theorem isBasic_op_preprojectiveAlgebra_A2 (K : Type u) [Field K] :
    TauCeti.IsBasic (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ :=
  (preprojectiveOpAlgEquiv K preprojectiveA2Quiver).toRingEquiv.isBasic_iff.mp
    (isBasic_preprojectiveAlgebra_A2 K)

private def aIdx (i : Fin 2) : Fin 4 := ![3, 2] i
private lemma aIdx_ne_vIdx (i j : Fin 2) : aIdx i ≠ Fin.castAdd 2 j := by
  fin_cases i <;> fin_cases j <;> decide
private lemma preprojA2Basis_zero_add_one (K : Type u) [Field K] :
    preprojectiveA2Basis K 0 + preprojectiveA2Basis K 1 = 1 := by
  simpa using LinearMap.congr_fun ((preprojectiveA2Basis K).ext fun j ↦ by
    fin_cases j <;> simp [add_mul] :
      LinearMap.mulLeft K (preprojectiveA2Basis K 0 + preprojectiveA2Basis K 1) = LinearMap.id) 1
private lemma preprojA2Basis_vIdx_mul_vIdx (K : Type u) [Field K] (i : Fin 2) :
    preprojectiveA2Basis K (Fin.castAdd 2 i) * preprojectiveA2Basis K (Fin.castAdd 2 i) =
      preprojectiveA2Basis K (Fin.castAdd 2 i) := by fin_cases i <;> simp
private lemma preprojA2Basis_vIdx_mul_aIdx (K : Type u) [Field K] (i : Fin 2) :
    preprojectiveA2Basis K (Fin.castAdd 2 i) * preprojectiveA2Basis K (aIdx i) =
      preprojectiveA2Basis K (aIdx i) := by fin_cases i <;> simp [aIdx]
private lemma preprojA2Basis_aIdx_mul_vIdx (K : Type u) [Field K] (i : Fin 2) :
    preprojectiveA2Basis K (aIdx i) * preprojectiveA2Basis K (Fin.castAdd 2 i) = 0 := by
  fin_cases i <;> simp [aIdx]
private lemma preprojA2Basis_repr_one_vIdx (K : Type u) [Field K] (i : Fin 2) :
    (preprojectiveA2Basis K).repr 1 (Fin.castAdd 2 i) = 1 := by
  rw [← preprojA2Basis_zero_add_one K, map_add]; fin_cases i <;> simp
private lemma preprojA2Basis_repr_mul_vIdx (K : Type u) [Field K] (i : Fin 2)
    (x y : preprojectiveAlgebra K preprojectiveA2Quiver) :
    (preprojectiveA2Basis K).repr (x * y) (Fin.castAdd 2 i) =
      (preprojectiveA2Basis K).repr x (Fin.castAdd 2 i) *
        (preprojectiveA2Basis K).repr y (Fin.castAdd 2 i) := by
  let c := (preprojectiveA2Basis K).coord (Fin.castAdd 2 i)
  have h1 : c.comp (LinearMap.mulLeft K x) = c x • c := (preprojectiveA2Basis K).ext fun k ↦ by
    have h2 : c.comp (LinearMap.mulRight K (preprojectiveA2Basis K k)) =
        c (preprojectiveA2Basis K k) • c := (preprojectiveA2Basis K).ext fun j ↦ by
      change c (preprojectiveA2Basis K j * preprojectiveA2Basis K k) =
        c (preprojectiveA2Basis K k) * c (preprojectiveA2Basis K j)
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [c]
    simpa [c, mul_comm] using LinearMap.congr_fun h2 x
  exact LinearMap.congr_fun h1 y
private lemma preprojA2Basis_aIdx_mul_eq (K : Type u) [Field K] (i : Fin 2)
    (a : preprojectiveAlgebra K preprojectiveA2Quiver) :
    preprojectiveA2Basis K (aIdx i) * a =
      (preprojectiveA2Basis K).repr a (Fin.castAdd 2 i.rev) • preprojectiveA2Basis K (aIdx i) :=
  LinearMap.congr_fun ((preprojectiveA2Basis K).ext fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [aIdx] :
      LinearMap.mulLeft K (preprojectiveA2Basis K (aIdx i)) =
        (LinearMap.toSpanSingleton K _ (preprojectiveA2Basis K (aIdx i))).comp
          ((preprojectiveA2Basis K).coord (Fin.castAdd 2 i.rev))) a
private lemma preprojA2Basis_mul_aIdx_eq (K : Type u) [Field K] (i : Fin 2)
    (a : preprojectiveAlgebra K preprojectiveA2Quiver) :
    a * preprojectiveA2Basis K (aIdx i) =
      (preprojectiveA2Basis K).repr a (Fin.castAdd 2 i) • preprojectiveA2Basis K (aIdx i) :=
  LinearMap.congr_fun ((preprojectiveA2Basis K).ext fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [aIdx] :
      LinearMap.mulRight K (preprojectiveA2Basis K (aIdx i)) =
        (LinearMap.toSpanSingleton K _ (preprojectiveA2Basis K (aIdx i))).comp
          ((preprojectiveA2Basis K).coord (Fin.castAdd 2 i))) a

end Algebra

/-! ### 2. Simple Right Modules `S₁`, `S₂` -/
section SimpleModules

/-- Carrier of the simple right module at vertex `i : Fin 2` over `Π(A₂)`. -/
@[ext] structure PreprojA2Simple (K : Type u) (i : Fin 2) where
  /-- The underlying `K`-coordinate. -/
  val : K

/-- Additive commutative group structure on `PreprojA2Simple K i`. -/
instance instAddCommGroupPreprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    AddCommGroup (PreprojA2Simple K i) :=
  Equiv.addCommGroup ⟨PreprojA2Simple.val, PreprojA2Simple.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Right `Π(A₂)`-module structure on `PreprojA2Simple K i` via vertex projection `eᵢ`. -/
noncomputable instance instModulePreprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    Module (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (PreprojA2Simple K i) where
  smul r x := ⟨(preprojectiveA2Basis K).repr r.unop (Fin.castAdd 2 i) * x.val⟩
  one_smul x := PreprojA2Simple.ext <| by
    change (preprojectiveA2Basis K).repr 1 _ * x.val = x.val
    rw [preprojA2Basis_repr_one_vIdx, one_mul]
  mul_smul r s x := PreprojA2Simple.ext <| by
    change (preprojectiveA2Basis K).repr (s.unop * r.unop) _ * x.val =
      (preprojectiveA2Basis K).repr r.unop _ * ((preprojectiveA2Basis K).repr s.unop _ * x.val)
    rw [preprojA2Basis_repr_mul_vIdx, mul_comm ((preprojectiveA2Basis K).repr s.unop _), mul_assoc]
  smul_zero _ := PreprojA2Simple.ext (mul_zero _)
  smul_add _ _ _ := PreprojA2Simple.ext (mul_add _ _ _)
  add_smul _ _ _ := PreprojA2Simple.ext <| by
    change (preprojectiveA2Basis K).repr (_ + _) _ * _ = _ * _ + _ * _; simp [add_mul]
  zero_smul _ := PreprojA2Simple.ext <| by
    let R := preprojectiveAlgebra K preprojectiveA2Quiver
    change (preprojectiveA2Basis K).repr (0 : Rᵐᵒᵖ).unop _ * _ = 0
    rw [MulOpposite.unop_zero, map_zero, Finsupp.zero_apply, zero_mul]

/-- The simple right module `Sᵢ` (`i : Fin 2`) over `preprojectiveAlgebra K A₂`. -/
noncomputable def preprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    ModuleCat.{u} (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ :=
  ModuleCat.of _ (PreprojA2Simple K i)

/-- The simple right module `S₁` (corresponding to vertex `0`). -/
noncomputable abbrev preprojA2SimpleOne (K : Type u) [Field K] := preprojA2Simple K 0
/-- The simple right module `S₂` (corresponding to vertex `1`). -/
noncomputable abbrev preprojA2SimpleTwo (K : Type u) [Field K] := preprojA2Simple K 1
/-- The family `![S₁, S₂]` of simple right modules over `Π(A₂)`. -/
noncomputable abbrev preprojA2SimpleFamily (K : Type u) [Field K] :
    Fin 2 → ModuleCat.{u} (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ := preprojA2Simple K

private lemma simple_ext {K : Type u} [Field K] {i : Fin 2} {x y : preprojA2Simple K i}
    (h : x.val = y.val) : x = y := PreprojA2Simple.ext h
private lemma simple_smul_val {K : Type u} [Field K] {i : Fin 2}
    (r : (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ) (x : preprojA2Simple K i) :
    (r • x).val = (preprojectiveA2Basis K).repr r.unop (Fin.castAdd 2 i) * x.val := rfl
@[simp] private lemma simple_val_zero (K : Type u) [Field K] (i : Fin 2) :
    (0 : preprojA2Simple K i).val = 0 := rfl
private noncomputable def simpleLinearEquiv (K : Type u) [Field K] (i : Fin 2) :
    (preprojA2Simple K i : Type u) ≃ₗ[K] K where
  toFun x := x.val; invFun c := ⟨c⟩; left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' c x := by
    change (algebraMap K (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ c • x).val = c * x.val
    rw [simple_smul_val, Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul,
      MulOpposite.unop_one, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      preprojA2Basis_repr_one_vIdx, smul_eq_mul, mul_one]

/-- Each `preprojA2Simple K i` is simple as a right `Π`-module. -/
instance instIsSimpleModulePreprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    IsSimpleModule (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Simple K i) := by
  have hnt : Nontrivial (preprojA2Simple K i) :=
    ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg PreprojA2Simple.val h)⟩⟩
  let _ : IsSimpleOrder (Submodule
      (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Simple K i)) :=
    { toNontrivial := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
      eq_bot_or_eq_top := fun N ↦ by
        by_cases hbot : N = ⊥
        · exact Or.inl hbot
        · right; rw [eq_top_iff]; intro y _
          obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hbot
          have hxv : x.val ≠ 0 := fun h ↦ hx0 (simple_ext h)
          have hsmul : (op ((y.val * x.val⁻¹) •
              (1 : preprojectiveAlgebra K preprojectiveA2Quiver))) • x = y := simple_ext <| by
            rw [simple_smul_val, MulOpposite.unop_op, map_smul, Finsupp.coe_smul, Pi.smul_apply,
              preprojA2Basis_repr_one_vIdx, smul_eq_mul, mul_one, mul_assoc, inv_mul_cancel₀ hxv,
              mul_one]
          exact hsmul ▸ N.smul_mem _ hxN }
  exact ⟨⟩

/-- Each `preprojA2Simple K i` is finite-dimensional over `K`. -/
instance instFiniteDimensionalPreprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    FiniteDimensional K (preprojA2Simple K i) := (simpleLinearEquiv K i).symm.finiteDimensional
/-- Each `preprojA2Simple K i` is Noetherian over `Πᵐᵒᵖ`. -/
instance instIsNoetherianPreprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    IsNoetherian (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Simple K i) :=
  isNoetherian_of_tower K inferInstance
/-- Each `preprojA2Simple K i` is Artinian over `Πᵐᵒᵖ`. -/
instance instIsArtinianPreprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    IsArtinian (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Simple K i) :=
  isArtinian_of_tower K inferInstance
/-- Each simple module `preprojA2Simple K i` has `K`-dimension `1`. -/
theorem finrank_preprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    Module.finrank K (preprojA2Simple K i) = 1 :=
  (simpleLinearEquiv K i).finrank_eq.trans (Module.finrank_self K)

/-- `op (preprojectiveA2Basis K j)` acts on `preprojA2Simple K i` as `1` for `j = i.castAdd 2`
and `0` otherwise. -/
theorem preprojA2Simple_basis_smul (K : Type u) [Field K] (i : Fin 2) (j : Fin 4)
    (x : preprojA2Simple K i) :
    op (preprojectiveA2Basis K j) • x = if j = Fin.castAdd 2 i then x else 0 := by
  by_cases h : j = Fin.castAdd 2 i
  · subst h; simp only [ite_true]; apply simple_ext
    rw [simple_smul_val, MulOpposite.unop_op, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_mul]
  · simp only [h, ite_false]; apply simple_ext
    rw [simple_smul_val, MulOpposite.unop_op, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Ne.symm h), zero_mul, simple_val_zero]

/-- Distinct simple modules `preprojA2Simple K i` and `preprojA2Simple K j` are non-isomorphic. -/
theorem preprojA2Simple_not_iso (K : Type u) [Field K] {i j : Fin 2} (hij : i ≠ j) :
    IsEmpty (preprojA2Simple K i ≅ preprojA2Simple K j) := by
  refine ⟨fun e ↦ ?_⟩; let u : preprojA2Simple K i := ⟨1⟩
  have h1 : op (preprojectiveA2Basis K (Fin.castAdd 2 i)) • (e.hom u) = e.hom u := by
    rw [← e.hom.hom.map_smul, preprojA2Simple_basis_smul]; simp
  have hne : Fin.castAdd 2 i ≠ Fin.castAdd 2 j := fun h ↦ hij (Fin.castAdd_injective _ _ h)
  have hzero : op (preprojectiveA2Basis K (Fin.castAdd 2 i)) • (e.hom u) = 0 := by
    simpa [hne] using preprojA2Simple_basis_smul K j (Fin.castAdd 2 i) (e.hom u)
  have hu0 : u = 0 := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    ((h1.symm.trans hzero).trans (map_zero e.hom.hom).symm)
  exact one_ne_zero (congrArg PreprojA2Simple.val hu0)

/-- `S₁` and `S₂` are not isomorphic. -/
theorem preprojA2SimpleOne_not_iso_two (K : Type u) [Field K] :
    IsEmpty (preprojA2SimpleOne K ≅ preprojA2SimpleTwo K) := preprojA2Simple_not_iso K (by decide)

/-- Every simple right module over the `A₂` preprojective algebra is isomorphic to `S₁` or `S₂`. -/
theorem preprojA2SimpleFamily_exhaustive (K : Type u) [Field K]
    (T : ModuleCat.{u} (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ)
    [IsSimpleModule (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ T] :
    ∃ i : Fin 2, Nonempty (T ≅ preprojA2SimpleFamily K i) := by
  let R := preprojectiveAlgebra K preprojectiveA2Quiver
  let M₀ : Submodule Rᵐᵒᵖ T :=
    { carrier := { x : T | ∀ k : Fin 2, op (preprojectiveA2Basis K (aIdx k)) • x = 0 }
      zero_mem' := fun _ ↦ smul_zero _
      add_mem' := fun hx hy k ↦ by rw [smul_add, hx k, hy k, add_zero]
      smul_mem' := fun r x hx k ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change op (preprojectiveA2Basis K (aIdx k)) • (op a • x) = 0
        rw [← mul_smul, ← op_mul, preprojA2Basis_mul_aIdx_eq]
        rw [op_smul, smul_assoc, hx k, smul_zero] }
  have hnt : Nontrivial T := IsSimpleModule.nontrivial Rᵐᵒᵖ T
  obtain ⟨t, ht0⟩ := exists_ne (0 : T)
  have hM₀_top : M₀ = ⊤ := (eq_bot_or_eq_top M₀).resolve_left <|
    (Submodule.ne_bot_iff M₀).mpr <| by
      by_cases h0 : op (preprojectiveA2Basis K (aIdx 0)) • t = 0
      · by_cases h1 : op (preprojectiveA2Basis K (aIdx 1)) • t = 0
        · exact ⟨t, fun k ↦ by fin_cases k <;> assumption, ht0⟩
        · exact ⟨op (preprojectiveA2Basis K (aIdx 1)) • t, fun k ↦ by
            rw [← mul_smul, ← op_mul]; fin_cases k <;> simp [aIdx], h1⟩
      · exact ⟨op (preprojectiveA2Basis K (aIdx 0)) • t, fun k ↦ by
          rw [← mul_smul, ← op_mul]; fin_cases k <;> simp [aIdx], h0⟩
  have hall : ∀ k : Fin 2, op (preprojectiveA2Basis K (aIdx k)) • t = 0 := by
    have htM : t ∈ M₀ := hM₀_top ▸ Submodule.mem_top; exact htM
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, op (preprojectiveA2Basis K (Fin.castAdd 2 i)) • t ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hsum : op (preprojectiveA2Basis K 0) • t + op (preprojectiveA2Basis K 1) • t = t := by
      rw [← add_smul, ← MulOpposite.op_add, preprojA2Basis_zero_add_one, op_one, one_smul]
    have h0 : op (preprojectiveA2Basis K 0) • t = 0 := hnone 0
    have h1 : op (preprojectiveA2Basis K 1) • t = 0 := hnone 1
    exact ht0 (by rw [← hsum, h0, h1, add_zero])
  let v : T := op (preprojectiveA2Basis K (Fin.castAdd 2 i)) • t
  have hv_act : ∀ a : R, op a • v = (preprojectiveA2Basis K).repr a (Fin.castAdd 2 i) • v :=
    fun a ↦ LinearMap.congr_fun ((preprojectiveA2Basis K).ext fun j ↦ by
      change op (preprojectiveA2Basis K j) • (op (preprojectiveA2Basis K _) • t) = _
      rw [← mul_smul, ← op_mul]
      have ha2 := hall 1; have ha3 := hall 0; simp [aIdx] at ha2 ha3
      fin_cases i <;> fin_cases j <;> simp [v, ha2, ha3] :
        ({ toFun := fun x ↦ op x • v,
           map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, add_smul],
           map_smul' := fun _ _ ↦ by rw [op_smul, smul_assoc]; rfl } : R →ₗ[K] T) =
          (LinearMap.toSpanSingleton K T v).comp
            ((preprojectiveA2Basis K).coord (Fin.castAdd 2 i))) a
  let φ : preprojA2Simple K i →ₗ[Rᵐᵒᵖ] T :=
    { toFun := fun x ↦ x.val • v, map_add' := fun _ _ ↦ add_smul _ _ _,
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change ((preprojectiveA2Basis K).repr a (Fin.castAdd 2 i) * x.val) • v = op a • (x.val • v)
        rw [mul_comm, mul_smul, ← hv_act a]
        change (algebraMap K Rᵐᵒᵖ x.val) • (op a • v) = op a • ((algebraMap K Rᵐᵒᵖ x.val) • v)
        rw [← mul_smul, Algebra.commutes, mul_smul] }
  let u : preprojA2Simple K i := ⟨1⟩
  have hφ_ne : φ ≠ 0 := fun h ↦ hi <| by
    have h1 := LinearMap.congr_fun h u
    rw [LinearMap.zero_apply] at h1; change (1 : K) • v = 0 at h1; rwa [one_smul] at h1
  exact ⟨i, ⟨(LinearEquiv.ofBijective φ
    ((LinearMap.bijective_or_eq_zero φ).resolve_right hφ_ne)).symm.toModuleIso⟩⟩

end SimpleModules

/-! ### 3. Indecomposable Projectives `P₁`, `P₂`, Covers, and Short Exact Sequences -/
section ProjectivesAndExactSequences

/-- Carrier of `Pᵢ = eᵢ Π` (`i : Fin 2`), realized as `{ x : Π // eᵢ * x = x }`. -/
@[ext] structure PreprojA2Proj (K : Type u) [Field K] (i : Fin 2) where
  /-- The underlying element of the `A₂` preprojective algebra. -/
  val : preprojectiveAlgebra K preprojectiveA2Quiver
  /-- Membership in the corner `eᵢ Π`. -/
  idemp_mul : preprojectiveA2Basis K (Fin.castAdd 2 i) * val = val

/-- Additive commutative group structure on `PreprojA2Proj K i`. -/
noncomputable instance instAddCommGroupPreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    AddCommGroup (PreprojA2Proj K i) where
  add x y := ⟨x.val + y.val, by rw [mul_add, x.idemp_mul, y.idemp_mul]⟩
  zero := ⟨0, mul_zero _⟩; neg x := ⟨-x.val, by rw [mul_neg, x.idemp_mul]⟩
  sub x y := ⟨x.val - y.val, by rw [mul_sub, x.idemp_mul, y.idemp_mul]⟩
  nsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.idemp_mul]⟩
  zsmul n x := ⟨n • x.val, by rw [mul_smul_comm, x.idemp_mul]⟩
  add_assoc _ _ _ := PreprojA2Proj.ext (add_assoc _ _ _)
  zero_add _ := PreprojA2Proj.ext (zero_add _); add_zero _ := PreprojA2Proj.ext (add_zero _)
  nsmul_zero _ := PreprojA2Proj.ext (zero_nsmul _)
  nsmul_succ _ _ := PreprojA2Proj.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := PreprojA2Proj.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := PreprojA2Proj.ext (zero_zsmul _)
  zsmul_succ' n a := PreprojA2Proj.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := PreprojA2Proj.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel _ := PreprojA2Proj.ext (neg_add_cancel _)
  add_comm _ _ := PreprojA2Proj.ext (add_comm _ _)

/-- Right `Π(A₂)`-module structure on `PreprojA2Proj K i` by right multiplication. -/
noncomputable instance instModulePreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    Module (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (PreprojA2Proj K i) where
  smul r x := ⟨x.val * r.unop, by rw [← mul_assoc, x.idemp_mul]⟩
  one_smul _ := PreprojA2Proj.ext (mul_one _)
  mul_smul _ _ _ := PreprojA2Proj.ext (mul_assoc _ _ _).symm
  smul_zero _ := PreprojA2Proj.ext (zero_mul _); smul_add _ _ _ := PreprojA2Proj.ext (add_mul _ _ _)
  add_smul _ _ _ := PreprojA2Proj.ext (mul_add _ _ _); zero_smul _ := PreprojA2Proj.ext (mul_zero _)

/-- The indecomposable projective right module `Pᵢ = eᵢ Π` (`i : Fin 2`) in `ModuleCat Πᵐᵒᵖ`. -/
noncomputable def preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    ModuleCat.{u} (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ :=
  ModuleCat.of _ (PreprojA2Proj K i)

/-- The indecomposable projective right module `P₁ = e₀ Π`. -/
noncomputable abbrev preprojA2ProjOne (K : Type u) [Field K] := preprojA2Proj K 0
/-- The indecomposable projective right module `P₂ = e₁ Π`. -/
noncomputable abbrev preprojA2ProjTwo (K : Type u) [Field K] := preprojA2Proj K 1

private lemma proj_ext {K : Type u} [Field K] {i : Fin 2} {x y : preprojA2Proj K i}
    (h : x.val = y.val) : x = y := PreprojA2Proj.ext h
private lemma proj_smul_val {K : Type u} [Field K] {i : Fin 2}
    (r : (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ) (x : preprojA2Proj K i) :
    (r • x).val = x.val * r.unop := rfl
@[simp] private lemma proj_val_zero (K : Type u) [Field K] (i : Fin 2) :
    (0 : preprojA2Proj K i).val = 0 := rfl
@[simp] private lemma proj_val_add (K : Type u) [Field K] (i : Fin 2)
    (x y : preprojA2Proj K i) : (x + y).val = x.val + y.val := rfl
private noncomputable def projGen (K : Type u) [Field K] (i : Fin 2) : preprojA2Proj K i :=
  ⟨preprojectiveA2Basis K (Fin.castAdd 2 i), preprojA2Basis_vIdx_mul_vIdx K i⟩
private lemma proj_val_eq (K : Type u) [Field K] (i : Fin 2) (x : preprojA2Proj K i) :
    x.val = (preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i) •
        preprojectiveA2Basis K (Fin.castAdd 2 i) +
      (preprojectiveA2Basis K).repr x.val (aIdx i) • preprojectiveA2Basis K (aIdx i) := by
  have heq : LinearMap.mulLeft K (preprojectiveA2Basis K (Fin.castAdd 2 i)) =
      (LinearMap.toSpanSingleton K _ (preprojectiveA2Basis K (Fin.castAdd 2 i))).comp
          ((preprojectiveA2Basis K).coord (Fin.castAdd 2 i)) +
        (LinearMap.toSpanSingleton K _ (preprojectiveA2Basis K (aIdx i))).comp
          ((preprojectiveA2Basis K).coord (aIdx i)) :=
    (preprojectiveA2Basis K).ext fun j ↦ by fin_cases i <;> fin_cases j <;> simp [aIdx]
  have hx := LinearMap.congr_fun heq x.val
  change preprojectiveA2Basis K (Fin.castAdd 2 i) * x.val = _ at hx
  rwa [x.idemp_mul] at hx
private lemma proj_smul_projGen (K : Type u) [Field K] (i : Fin 2) (x : preprojA2Proj K i) :
    op x.val • projGen K i = x := proj_ext x.idemp_mul
private noncomputable def projLinearEquiv (K : Type u) [Field K] (i : Fin 2) :
    (preprojA2Proj K i : Type u) ≃ₗ[K] K × K where
  toFun x := ((preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i),
    (preprojectiveA2Basis K).repr x.val (aIdx i))
  invFun p := ⟨p.1 • preprojectiveA2Basis K (Fin.castAdd 2 i) +
      p.2 • preprojectiveA2Basis K (aIdx i), by
    rw [mul_add, mul_smul_comm, mul_smul_comm, preprojA2Basis_vIdx_mul_vIdx,
      preprojA2Basis_vIdx_mul_aIdx]⟩
  left_inv x := proj_ext (proj_val_eq K i x).symm
  right_inv p := by ext <;> simp [(aIdx_ne_vIdx i i).symm, aIdx_ne_vIdx i i]
  map_add' x y := by ext <;> simp
  map_smul' r x := by
    have hv : (r • x).val = r • x.val := by
      change (algebraMap K (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ r • x).val = r • x.val
      rw [proj_smul_val, Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul,
        MulOpposite.unop_one, mul_smul_comm, mul_one]
    ext <;> simp [hv]

/-- Each `preprojA2Proj K i` is finite-dimensional over `K`. -/
instance instFiniteDimensionalPreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    FiniteDimensional K (preprojA2Proj K i) := (projLinearEquiv K i).symm.finiteDimensional
/-- Each `preprojA2Proj K i` is Noetherian over `Πᵐᵒᵖ`. -/
instance instIsNoetherianPreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    IsNoetherian (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Proj K i) :=
  isNoetherian_of_tower K inferInstance
/-- Each `preprojA2Proj K i` is Artinian over `Πᵐᵒᵖ`. -/
instance instIsArtinianPreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    IsArtinian (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Proj K i) :=
  isArtinian_of_tower K inferInstance
/-- Each `preprojA2Proj K i` has `K`-dimension `2`. -/
theorem finrank_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    Module.finrank K (preprojA2Proj K i) = 2 := by
  rw [(projLinearEquiv K i).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Each `preprojA2Proj K i` is projective as a `Πᵐᵒᵖ`-module (a direct summand of `Πᵐᵒᵖ`). -/
instance instModuleProjectivePreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    Module.Projective (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Proj K i) := by
  let R := preprojectiveAlgebra K preprojectiveA2Quiver
  let ι : preprojA2Proj K i →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun x ↦ op x.val, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        dsimp only [RingHom.id_apply]; rw [proj_smul_val, MulOpposite.unop_op, op_mul]; rfl }
  let ρ : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] preprojA2Proj K i :=
    { toFun := fun y ↦ ⟨preprojectiveA2Basis K (Fin.castAdd 2 i) * y.unop, by
        rw [← mul_assoc, preprojA2Basis_vIdx_mul_vIdx]⟩
      map_add' := fun _ _ ↦ proj_ext (mul_add _ _ _)
      map_smul' := fun r y ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        dsimp only [RingHom.id_apply]; apply PreprojA2Proj.ext
        change preprojectiveA2Basis K (Fin.castAdd 2 i) * (y.unop * a) =
          (preprojectiveA2Basis K (Fin.castAdd 2 i) * y.unop) * a; rw [mul_assoc] }
  exact Module.Projective.of_split ι ρ (LinearMap.ext fun x ↦ proj_ext x.idemp_mul)

/-- Each `preprojA2Proj K i` is categorically projective in `ModuleCat Πᵐᵒᵖ`. -/
instance instProjectivePreprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    Projective (preprojA2Proj K i) :=
  ModuleCat.projective_of_categoryTheory_projective (preprojA2Proj K i)

/-- Inclusion morphism `S_{1-i} ⟶ Pᵢ` sending `⟨c⟩` to `c • arrow_i`. -/
noncomputable def preprojA2SimpleIncl (K : Type u) [Field K] (i : Fin 2) :
    preprojA2Simple K i.rev ⟶ preprojA2Proj K i :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.val • preprojectiveA2Basis K (aIdx i), by
        rw [mul_smul_comm, preprojA2Basis_vIdx_mul_aIdx]⟩
      map_add' := fun _ _ ↦ PreprojA2Proj.ext (add_smul _ _ _)
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        dsimp only [RingHom.id_apply]; apply PreprojA2Proj.ext
        change ((preprojectiveA2Basis K).repr a _ * x.val) • preprojectiveA2Basis K (aIdx i) =
          (x.val • preprojectiveA2Basis K (aIdx i)) * a
        rw [smul_mul_assoc, preprojA2Basis_aIdx_mul_eq, smul_smul, mul_comm] }

/-- Quotient projection `Pᵢ ⟶ Sᵢ` reading the `eᵢ`-coordinate. -/
noncomputable def preprojA2ProjCover (K : Type u) [Field K] (i : Fin 2) :
    preprojA2Proj K i ⟶ preprojA2Simple K i :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨(preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i)⟩
      map_add' := fun x y ↦ PreprojA2Simple.ext <| by
        change (preprojectiveA2Basis K).repr (x.val + y.val) _ = _ + _; simp
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        dsimp only [RingHom.id_apply]; apply PreprojA2Simple.ext
        change (preprojectiveA2Basis K).repr (x.val * a) _ =
          (preprojectiveA2Basis K).repr a _ * (preprojectiveA2Basis K).repr x.val _
        rw [preprojA2Basis_repr_mul_vIdx, mul_comm] }

private lemma preprojA2ProjCover_projGen (K : Type u) [Field K] (i : Fin 2) :
    (preprojA2ProjCover K i).hom (projGen K i) = ⟨1⟩ :=
  simple_ext <| by
    change (preprojectiveA2Basis K).repr (preprojectiveA2Basis K (Fin.castAdd 2 i)) _ = 1; simp

/-- Projective cover `P₁ ⟶ S₁`. -/
noncomputable abbrev preprojA2ProjCoverOne (K : Type u) [Field K] :
    preprojA2ProjOne K ⟶ preprojA2SimpleOne K := preprojA2ProjCover K 0
/-- Projective cover `P₂ ⟶ S₂`. -/
noncomputable abbrev preprojA2ProjCoverTwo (K : Type u) [Field K] :
    preprojA2ProjTwo K ⟶ preprojA2SimpleTwo K := preprojA2ProjCover K 1

/-- The short complex `S_{1-i} ⟶ Pᵢ ⟶ Sᵢ` in `ModuleCat Πᵐᵒᵖ`. -/
noncomputable abbrev preprojA2ProjShortComplex (K : Type u) [Field K] (i : Fin 2) :
    ShortComplex (ModuleCat.{u} (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ) :=
  ShortComplex.mk (preprojA2SimpleIncl K i) (preprojA2ProjCover K i) (by
    apply ModuleCat.hom_ext; ext x; apply simple_ext
    change (preprojectiveA2Basis K).repr (x.val • preprojectiveA2Basis K (aIdx i)) _ = 0
    simp [aIdx_ne_vIdx])
/-- The short complex `S₂ ⟶ P₁ ⟶ S₁` in `ModuleCat Πᵐᵒᵖ`. -/
noncomputable abbrev preprojA2ProjOneShortComplex (K : Type u) [Field K] :=
  preprojA2ProjShortComplex K 0
/-- The short complex `S₁ ⟶ P₂ ⟶ S₂` in `ModuleCat Πᵐᵒᵖ`. -/
noncomputable abbrev preprojA2ProjTwoShortComplex (K : Type u) [Field K] :=
  preprojA2ProjShortComplex K 1

/-- For each `i : Fin 2`, the sequence `0 → S_{1-i} → Pᵢ → Sᵢ → 0` is short exact. -/
theorem preprojA2Proj_shortExact (K : Type u) [Field K] (i : Fin 2) :
    (preprojA2ProjShortComplex K i).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]; intro x hx
    have hv : (preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i) = 0 :=
      congrArg PreprojA2Simple.val hx
    refine ⟨⟨(preprojectiveA2Basis K).repr x.val (aIdx i)⟩, proj_ext ?_⟩
    change (preprojectiveA2Basis K).repr x.val (aIdx i) • preprojectiveA2Basis K (aIdx i) = x.val
    nth_rw 2 [proj_val_eq K i x]; rw [hv, zero_smul, zero_add]
  · refine (ModuleCat.mono_iff_injective _).mpr fun x y hxy ↦ simple_ext ?_
    have hval : x.val • preprojectiveA2Basis K (aIdx i) =
        y.val • preprojectiveA2Basis K (aIdx i) := congrArg PreprojA2Proj.val hxy
    simpa using congrArg (fun z ↦ (preprojectiveA2Basis K).repr z (aIdx i)) hval
  · refine (ModuleCat.epi_iff_surjective _).mpr fun y ↦
      ⟨⟨y.val • preprojectiveA2Basis K (Fin.castAdd 2 i),
        by rw [mul_smul_comm, preprojA2Basis_vIdx_mul_vIdx]⟩, simple_ext ?_⟩
    change (preprojectiveA2Basis K).repr (y.val • preprojectiveA2Basis K _) _ = y.val; simp

/-- The sequence `0 → S₂ → P₁ → S₁ → 0` is short exact in `ModuleCat Πᵐᵒᵖ`. -/
theorem preprojA2ProjOne_shortExact (K : Type u) [Field K] :
    (preprojA2ProjOneShortComplex K).ShortExact := preprojA2Proj_shortExact K 0
/-- The sequence `0 → S₁ → P₂ → S₂ → 0` is short exact in `ModuleCat Πᵐᵒᵖ`. -/
theorem preprojA2ProjTwo_shortExact (K : Type u) [Field K] :
    (preprojA2ProjTwoShortComplex K).ShortExact := preprojA2Proj_shortExact K 1

/-- Every `Πᵐᵒᵖ`-submodule of `Pᵢ` is either `⊥`, the unique simple submodule `range ιᵢ`, or `⊤`. -/
theorem submodule_preprojA2Proj_cases (K : Type u) [Field K] (i : Fin 2)
    (N : Submodule (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Proj K i)) :
    N = ⊥ ∨ N = LinearMap.range (preprojA2SimpleIncl K i).hom ∨ N = ⊤ := by
  by_cases hle : N ≤ LinearMap.range (preprojA2SimpleIncl K i).hom
  · have hinj : Function.Injective (preprojA2SimpleIncl K i).hom :=
      (ModuleCat.mono_iff_injective _).mp (preprojA2Proj_shortExact K i).mono_f
    have : IsSimpleModule (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ
        (LinearMap.range (preprojA2SimpleIncl K i).hom) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective (preprojA2SimpleIncl K i).hom hinj).symm
    exact (IsSimpleModule.isAtom.le_iff.mp hle).imp id Or.inl
  · right; right
    have hnot : ¬ ∀ x ∈ N, (preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i) = 0 := by
      intro hall; apply hle; intro x hx
      exact (preprojA2Proj_shortExact K i).exact.moduleCat_range_eq_ker ▸
        (simple_ext (hall x hx) : x ∈ LinearMap.ker (preprojA2ProjCover K i).hom)
    push Not at hnot; obtain ⟨x, hxN, hxv⟩ := hnot
    have hxv_mul : x.val * preprojectiveA2Basis K (Fin.castAdd 2 i) =
        (preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i) •
          preprojectiveA2Basis K (Fin.castAdd 2 i) := by
      nth_rw 1 [proj_val_eq K i x]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, preprojA2Basis_vIdx_mul_vIdx,
        preprojA2Basis_aIdx_mul_vIdx, smul_zero, add_zero]
    have hgen : projGen K i ∈ N := by
      have hsmul : op (((preprojectiveA2Basis K).repr x.val (Fin.castAdd 2 i))⁻¹ •
          preprojectiveA2Basis K (Fin.castAdd 2 i)) • x = projGen K i := proj_ext <| by
        rw [proj_smul_val, MulOpposite.unop_op, mul_smul_comm, hxv_mul, smul_smul,
          inv_mul_cancel₀ hxv, one_smul]; rfl
      exact hsmul ▸ N.smul_mem _ hxN
    exact eq_top_iff.mpr fun y _ ↦ (proj_smul_projGen K i y) ▸ N.smul_mem _ hgen

/-- Each `preprojA2ProjCover K i : Pᵢ ⟶ Sᵢ` is a projective cover. -/
theorem isProjectiveCover_preprojA2ProjCover (K : Type u) [Field K] (i : Fin 2) :
    TauCeti.IsProjectiveCover (preprojA2ProjCover K i).hom where
  projective := inferInstance
  surjective := (ModuleCat.epi_iff_surjective _).mp (preprojA2Proj_shortExact K i).epi_g
  isSuperfluous_ker := by
    rw [TauCeti.isSuperfluous_iff]; intro N hN
    have hker : LinearMap.ker (preprojA2ProjCover K i).hom =
        LinearMap.range (preprojA2SimpleIncl K i).hom :=
      (preprojA2Proj_shortExact K i).exact.moduleCat_range_eq_ker.symm
    have hne : LinearMap.ker (preprojA2ProjCover K i).hom ≠ ⊤ := fun htop ↦ by
      have h1 : (preprojA2ProjCover K i).hom (projGen K i) = 0 :=
        (LinearMap.ker_eq_top.mp htop) ▸ rfl
      rw [preprojA2ProjCover_projGen] at h1; exact one_ne_zero (congrArg PreprojA2Simple.val h1)
    rcases submodule_preprojA2Proj_cases K i N with rfl | hrange | htop
    · exact False.elim (hne (by simpa using hN))
    · exact False.elim (hne (by simpa [← hker, hrange] using hN))
    · exact htop

/-- `preprojA2ProjCoverOne K : P₁ ⟶ S₁` is a projective cover. -/
theorem isProjectiveCover_preprojA2ProjCoverOne (K : Type u) [Field K] :
    TauCeti.IsProjectiveCover (preprojA2ProjCoverOne K).hom :=
  isProjectiveCover_preprojA2ProjCover K 0
/-- `preprojA2ProjCoverTwo K : P₂ ⟶ S₂` is a projective cover. -/
theorem isProjectiveCover_preprojA2ProjCoverTwo (K : Type u) [Field K] :
    TauCeti.IsProjectiveCover (preprojA2ProjCoverTwo K).hom :=
  isProjectiveCover_preprojA2ProjCover K 1

end ProjectivesAndExactSequences

/-! ### 4. Bricks, Indecomposability, $\tau$-Rigidity, and Non-Isomorphism -/
section BricksAndTauRigidity

/-- Each `preprojA2Proj K i` is a brick (`End(Pᵢ) ≅ K`). -/
theorem isBrick_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    IsBrick (preprojA2Proj K i) := by
  let R := preprojectiveAlgebra K preprojectiveA2Quiver
  refine ⟨fun hz ↦ ?_, fun f hf ↦ ?_⟩
  · have hsub : Subsingleton (preprojA2Proj K i) := ModuleCat.isZero_iff_subsingleton.mp hz
    have h0 : (projGen K i).val = (0 : preprojA2Proj K i).val :=
      congrArg PreprojA2Proj.val (Subsingleton.elim (projGen K i) 0)
    have h1 := congrArg (fun z ↦ (preprojectiveA2Basis K).repr z (Fin.castAdd 2 i)) h0
    simp [projGen] at h1
  · let y := f.hom (projGen K i)
    have hy_idem : y = op (preprojectiveA2Basis K (Fin.castAdd 2 i)) • y := by
      have hgen : projGen K i = op (preprojectiveA2Basis K (Fin.castAdd 2 i)) • projGen K i :=
        proj_ext (preprojA2Basis_vIdx_mul_vIdx K i).symm
      calc y = f.hom (op (preprojectiveA2Basis K _) • projGen K i) := congrArg f.hom hgen
        _ = op (preprojectiveA2Basis K _) • y := f.hom.map_smul _ _
    let c : K := (preprojectiveA2Basis K).repr y.val (Fin.castAdd 2 i)
    have hy_eq : y = ⟨c • preprojectiveA2Basis K (Fin.castAdd 2 i), by
        rw [mul_smul_comm, preprojA2Basis_vIdx_mul_vIdx]⟩ := by
      rw [hy_idem]; apply proj_ext
      change y.val * preprojectiveA2Basis K (Fin.castAdd 2 i) =
        c • preprojectiveA2Basis K (Fin.castAdd 2 i)
      nth_rw 1 [proj_val_eq K i y]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, preprojA2Basis_vIdx_mul_vIdx,
        preprojA2Basis_aIdx_mul_vIdx, smul_zero, add_zero]
    have hf_eq : f = c • 𝟙 (preprojA2Proj K i) := by
      apply ModuleCat.hom_ext; ext x; apply proj_ext
      calc (f.hom x).val = (f.hom (op x.val • projGen K i)).val := by rw [proj_smul_projGen]
        _ = (op x.val • y).val := by rw [f.hom.map_smul]
        _ = (c • preprojectiveA2Basis K (Fin.castAdd 2 i)) * x.val := by rw [hy_eq]; rfl
        _ = c • x.val := by rw [smul_mul_assoc, x.idemp_mul]
        _ = x.val * (algebraMap K Rᵐᵒᵖ c).unop := by
            rw [Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul, MulOpposite.unop_one,
              mul_smul_comm, mul_one]
        _ = ((c • 𝟙 (preprojA2Proj K i)).hom x).val := by
            change _ = ((algebraMap K Rᵐᵒᵖ c) • x).val; rw [proj_smul_val]
    have hc : c ≠ 0 := fun hc0 ↦ hf (by rw [hf_eq, hc0, zero_smul])
    refine ⟨⟨c⁻¹ • 𝟙 (preprojA2Proj K i), ?_, ?_⟩⟩
    · rw [hf_eq, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    · rw [hf_eq, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
        inv_mul_cancel₀ hc, one_smul]

/-- `P₁` is a brick. -/
theorem isBrick_preprojA2ProjOne (K : Type u) [Field K] : IsBrick (preprojA2ProjOne K) :=
  isBrick_preprojA2Proj K 0
/-- `P₂` is a brick. -/
theorem isBrick_preprojA2ProjTwo (K : Type u) [Field K] : IsBrick (preprojA2ProjTwo K) :=
  isBrick_preprojA2Proj K 1
/-- Each `preprojA2Proj K i` is indecomposable. -/
theorem indecomposable_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    Indecomposable (preprojA2Proj K i) := (isBrick_preprojA2Proj K i).indecomposable
/-- `P₁` is indecomposable. -/
theorem indecomposable_preprojA2ProjOne (K : Type u) [Field K] :
    Indecomposable (preprojA2ProjOne K) := indecomposable_preprojA2Proj K 0
/-- `P₂` is indecomposable. -/
theorem indecomposable_preprojA2ProjTwo (K : Type u) [Field K] :
    Indecomposable (preprojA2ProjTwo K) := indecomposable_preprojA2Proj K 1

/-- Each `preprojA2Proj K i` is $\tau$-rigid. -/
theorem isTauRigid_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    let : Module.Finite (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2Proj K i) :=
      Module.Finite.of_restrictScalars_finite K _ _
    IsTauRigid K (preprojA2Proj K i) := isTauRigid_of_projective (k := K) (preprojA2Proj K i)
/-- `P₁` is $\tau$-rigid. -/
theorem isTauRigid_preprojA2ProjOne (K : Type u) [Field K] :
    let : Module.Finite (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2ProjOne K) :=
      Module.Finite.of_restrictScalars_finite K _ _
    IsTauRigid K (preprojA2ProjOne K) := isTauRigid_preprojA2Proj K 0
/-- `P₂` is $\tau$-rigid. -/
theorem isTauRigid_preprojA2ProjTwo (K : Type u) [Field K] :
    let : Module.Finite (preprojectiveAlgebra K preprojectiveA2Quiver)ᵐᵒᵖ (preprojA2ProjTwo K) :=
      Module.Finite.of_restrictScalars_finite K _ _
    IsTauRigid K (preprojA2ProjTwo K) := isTauRigid_preprojA2Proj K 1

/-- `P₁` is left finite. -/
theorem isLeftFiniteModule_preprojA2ProjOne (K : Type u) [Field K] :
    IsLeftFiniteModule K (preprojA2ProjOne K) :=
  IsLeftFiniteModule.of_isTauRigid K (isTauRigid_preprojA2ProjOne K)
/-- `P₂` is left finite. -/
theorem isLeftFiniteModule_preprojA2ProjTwo (K : Type u) [Field K] :
    IsLeftFiniteModule K (preprojA2ProjTwo K) :=
  IsLeftFiniteModule.of_isTauRigid K (isTauRigid_preprojA2ProjTwo K)

/-- Distinct indecomposable projectives `P₁` and `P₂` are not isomorphic. -/
theorem preprojA2Proj_not_iso (K : Type u) [Field K] {i j : Fin 2} (hij : i ≠ j) :
    IsEmpty (preprojA2Proj K i ≅ preprojA2Proj K j) := by
  refine ⟨fun e ↦ ?_⟩
  let f : preprojA2Proj K j ⟶ preprojA2Simple K i := e.inv ≫ preprojA2ProjCover K i
  have hfj : f.hom (projGen K j) = 0 := by
    have hsmul : op (preprojectiveA2Basis K (Fin.castAdd 2 j)) • projGen K j = projGen K j :=
      proj_ext (preprojA2Basis_vIdx_mul_vIdx K j)
    have hne : Fin.castAdd 2 j ≠ Fin.castAdd 2 i := fun h ↦ hij.symm (Fin.castAdd_injective _ _ h)
    calc f.hom (projGen K j)
        = f.hom (op (preprojectiveA2Basis K _) • projGen K j) := by rw [hsmul]
      _ = op (preprojectiveA2Basis K _) • f.hom (projGen K j) := f.hom.map_smul _ _
      _ = 0 := by simpa [hne] using
          preprojA2Simple_basis_smul K i (Fin.castAdd 2 j) (f.hom (projGen K j))
  have hf0 : f = 0 := by
    apply ModuleCat.hom_ext; ext x
    calc f.hom x = f.hom (op x.val • projGen K j) := by rw [proj_smul_projGen]
      _ = op x.val • f.hom (projGen K j) := f.hom.map_smul _ _
      _ = 0 := by rw [hfj, smul_zero]
  have hpi0 : (preprojA2ProjCover K i).hom (projGen K i) = 0 := by
    have h : preprojA2ProjCover K i = e.hom ≫ f := by simp [f]
    rw [h, hf0, comp_zero]; rfl
  rw [preprojA2ProjCover_projGen] at hpi0
  exact one_ne_zero (congrArg PreprojA2Simple.val hpi0)

/-- `P₁` and `P₂` are not isomorphic. -/
theorem preprojA2ProjOne_not_iso_two (K : Type u) [Field K] :
    IsEmpty (preprojA2ProjOne K ≅ preprojA2ProjTwo K) := preprojA2Proj_not_iso K (by decide)

end BricksAndTauRigidity

/-! ### 5. Dimension Vectors and Newton Polytopes -/
section DimensionVectorsAndPolytopes

private lemma dimVector_preprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    dimVector (preprojA2SimpleFamily K) (preprojA2Simple K i) = fun j ↦ if j = i then 1 else 0 := by
  funext j; rw [dimVector_apply]
  by_cases hji : j = i
  · subst hji; simp [TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
      (preprojA2Simple K j) (LinearEquiv.refl _ _)]
  · simp only [hji, ↓reduceIte]
    exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule
      (preprojA2Simple K j) ⟨fun e ↦ (preprojA2Simple_not_iso K (Ne.symm hji)).false e.toModuleIso⟩
private lemma dimVector_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    dimVector (preprojA2SimpleFamily K) (preprojA2Proj K i) = ![1, 1] := by
  have hadd := dimVector_add_of_shortExact (preprojA2SimpleFamily K) (preprojA2Proj_shortExact K i)
  change dimVector (preprojA2SimpleFamily K) (preprojA2Proj K i) =
    dimVector (preprojA2SimpleFamily K) (preprojA2Simple K i.rev) +
      dimVector (preprojA2SimpleFamily K) (preprojA2Simple K i) at hadd
  rw [hadd]; funext j; fin_cases i <;> fin_cases j <;> simp [dimVector_preprojA2Simple]

/-- The dimension vector of `P₁` is `(1, 1)`. -/
theorem dimVector_preprojA2ProjOne (K : Type u) [Field K] :
    dimVector (preprojA2SimpleFamily K) (preprojA2ProjOne K) = ![1, 1] :=
  dimVector_preprojA2Proj K 0
/-- The dimension vector of `P₂` is `(1, 1)`. -/
theorem dimVector_preprojA2ProjTwo (K : Type u) [Field K] :
    dimVector (preprojA2SimpleFamily K) (preprojA2ProjTwo K) = ![1, 1] :=
  dimVector_preprojA2Proj K 1
/-- `P₁` and `P₂` have the same dimension vector `(1, 1)`. -/
theorem dimVector_preprojA2ProjOne_eq_two (K : Type u) [Field K] :
    dimVector (preprojA2SimpleFamily K) (preprojA2ProjOne K) =
      dimVector (preprojA2SimpleFamily K) (preprojA2ProjTwo K) :=
  (dimVector_preprojA2ProjOne K).trans (dimVector_preprojA2ProjTwo K).symm

private lemma dimVectorReal_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    dimVectorReal (preprojA2SimpleFamily K) (preprojA2Proj K i) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] := by
  ext j; rw [dimVectorReal_apply, dimVector_preprojA2Proj K i]; fin_cases j <;> simp
private lemma dimVectorReal_preprojA2Simple (K : Type u) [Field K] (i : Fin 2) :
    dimVectorReal (preprojA2SimpleFamily K) (preprojA2Simple K i) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (if i = 0 then ![1, 0] else ![0, 1]) := by
  ext j; rw [dimVectorReal_apply, dimVector_preprojA2Simple]; fin_cases i <;> fin_cases j <;> simp
private lemma quotientDimVectors_preprojA2Proj (K : Type u) [Field K] (i : Fin 2) :
    quotientDimVectors (preprojA2SimpleFamily K) (preprojA2Proj K i) =
      { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (if i = 0 then ![1, 0] else ![0, 1]),
        0 } := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [quotientDimVectors_eq_submodule_quotient] at hv; obtain ⟨N, rfl⟩ := hv
    let R := preprojectiveAlgebra K preprojectiveA2Quiver
    let _ : IsNoetherian Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (preprojA2Proj K i ⧸ N)) :=
      inferInstanceAs (IsNoetherian Rᵐᵒᵖ (preprojA2Proj K i ⧸ N))
    let _ : IsArtinian Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (preprojA2Proj K i ⧸ N)) :=
      inferInstanceAs (IsArtinian Rᵐᵒᵖ (preprojA2Proj K i ⧸ N))
    rcases submodule_preprojA2Proj_cases K i N with rfl | hrange | rfl
    · exact Or.inl <| by
        rw [dimVectorReal_of_iso _ (Submodule.quotEquivOfEqBot ⊥ rfl).toModuleIso,
          dimVectorReal_preprojA2Proj]
    · right; left
      have hker : N = LinearMap.ker (preprojA2ProjCover K i).hom :=
        hrange.trans (preprojA2Proj_shortExact K i).exact.moduleCat_range_eq_ker
      have hsurj : Function.Surjective (preprojA2ProjCover K i).hom :=
        (ModuleCat.epi_iff_surjective _).mp (preprojA2Proj_shortExact K i).epi_g
      rw [dimVectorReal_of_iso _ ((Submodule.quotEquivOfEq _ _ hker).trans
        ((preprojA2ProjCover K i).hom.quotKerEquivOfSurjective hsurj)).toModuleIso,
        dimVectorReal_preprojA2Simple]
    · refine Or.inr (Or.inr (Set.mem_singleton_iff.mpr ?_))
      have hsub : Subsingleton (ModuleCat.of Rᵐᵒᵖ (preprojA2Proj K i ⧸ (⊤ : Submodule Rᵐᵒᵖ _))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      have hz : IsZero (ModuleCat.of Rᵐᵒᵖ (preprojA2Proj K i ⧸ (⊤ : Submodule Rᵐᵒᵖ _))) :=
        ModuleCat.isZero_iff_subsingleton.mpr hsub
      have : Subsingleton (0 : ModuleCat.{u} Rᵐᵒᵖ) :=
        ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      rw [dimVectorReal_of_iso _ (hz.iso (isZero_zero _)), dimVectorReal_zero]
  · rcases hv with rfl | rfl | rfl
    · rw [← dimVectorReal_preprojA2Proj K i]; exact dimVectorReal_mem_quotientDimVectors _ _
    · rw [← dimVectorReal_preprojA2Simple K i]
      have : Epi (preprojA2ProjCover K i) := (preprojA2Proj_shortExact K i).epi_g
      exact dimVectorReal_mem_quotientDimVectors_of_epi _ (preprojA2ProjCover K i)
    · exact zero_mem_quotientDimVectors _ _

/-- The quotient dimension vectors of `P₁` are `{(1, 1), (1, 0), (0, 0)}`. -/
theorem quotientDimVectors_preprojA2ProjOne (K : Type u) [Field K] :
    quotientDimVectors (preprojA2SimpleFamily K) (preprojA2ProjOne K) =
      { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], 0 } := by
  simpa using quotientDimVectors_preprojA2Proj K 0

/-- The quotient dimension vectors of `P₂` are `{(1, 1), (0, 1), (0, 0)}`. -/
theorem quotientDimVectors_preprojA2ProjTwo (K : Type u) [Field K] :
    quotientDimVectors (preprojA2SimpleFamily K) (preprojA2ProjTwo K) =
      { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1], 0 } := by
  simpa using quotientDimVectors_preprojA2Proj K 1

/-- The Newton polytope of `P₁` is the convex hull of `{(1, 1), (1, 0), (0, 0)}`. -/
theorem newtonPolytope_preprojA2ProjOne (K : Type u) [Field K] :
    newtonPolytope (preprojA2SimpleFamily K) (preprojA2ProjOne K) =
      convexHull ℝ { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], 0 } := by
  rw [newtonPolytope_def, quotientDimVectors_preprojA2ProjOne]

/-- The Newton polytope of `P₂` is the convex hull of `{(1, 1), (0, 1), (0, 0)}`. -/
theorem newtonPolytope_preprojA2ProjTwo (K : Type u) [Field K] :
    newtonPolytope (preprojA2SimpleFamily K) (preprojA2ProjTwo K) =
      convexHull ℝ { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1], 0 } := by
  rw [newtonPolytope_def, quotientDimVectors_preprojA2ProjTwo]

/-- The Newton polytopes of `P₁` and `P₂` are distinct: `(1, 0) ∈ 𝒩(P₁)` while
every `w ∈ 𝒩(P₂)` satisfies `w 0 ≤ w 1`. -/
theorem newtonPolytope_preprojA2ProjOne_ne_two (K : Type u) [Field K] :
    newtonPolytope (preprojA2SimpleFamily K) (preprojA2ProjOne K) ≠
      newtonPolytope (preprojA2SimpleFamily K) (preprojA2ProjTwo K) := by
  intro heq
  let v₁₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hv₁₀_mem : v₁₀ ∈ newtonPolytope (preprojA2SimpleFamily K) (preprojA2ProjOne K) := by
    rw [newtonPolytope_preprojA2ProjOne]; exact subset_convexHull ℝ _ (by simp [v₁₀])
  have hconv : Convex ℝ { w : EuclideanSpace ℝ (Fin 2) | w 0 ≤ w 1 } :=
    fun x hx y hy a b ha hb _ ↦ by
      have hx' : x 0 ≤ x 1 := hx; have hy' : y 0 ≤ y 1 := hy
      change a * x 0 + b * y 0 ≤ a * x 1 + b * y 1; nlinarith
  have hle : ∀ w ∈ newtonPolytope (preprojA2SimpleFamily K) (preprojA2ProjTwo K), w 0 ≤ w 1 := by
    rw [newtonPolytope_preprojA2ProjTwo]
    refine convexHull_min ?_ hconv
    rintro w (rfl | rfl | rfl) <;> simp
  have h10 := hle v₁₀ (heq ▸ hv₁₀_mem)
  have h01 : (1 : ℝ) ≤ 0 := by simpa [v₁₀] using h10
  norm_num at h01

end DimensionVectorsAndPolytopes

end Papers.arxiv_2501_07310

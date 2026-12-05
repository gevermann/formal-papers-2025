module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.CycleStructures
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability of Affine Conjugacy and Affine Equivalence Classes (`Lemma \ref{lem:CS3}`)

This module proves the equivalence-class stability results of Section 5 of `arXiv:2507.14370`:
- Adding a control wire preserves and reflects `AffineConjugate` for all permutations,
- Any non-identity affine permutation fixes at most $2^{m-1}$ states,
- Two-sided affine equivalence coincides with affine conjugacy for all length-$k$ cycle structures
  on $m \ge k$ qubits,
- `Lemma \ref{lem:CS3}` (L481): the number of affine-equivalence classes of length-$k$ cycle
  structures is constant for all $m > k - 1$ (i.e. $m \ge k$).
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString

/-! ### Stability of Affine Conjugacy and Affine Equivalence Classes (`Lemma \ref{lem:CS3}`) -/

/-- Extend a linear isomorphism between two subspaces `W₁, W₂` of `Fin m → ZMod 2` to a linear
automorphism of the full space `Fin m → ZMod 2`. -/
private theorem exists_linearEquiv_extending {m : ℕ}
    {W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2)} (e : W₁ ≃ₗ[ZMod 2] W₂) :
    ∃ E : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2), ∀ w : W₁, E w.1 = (e w).1 := by
  rcases Submodule.exists_isCompl W₁ with ⟨U₁, hU₁⟩
  rcases Submodule.exists_isCompl W₂ with ⟨U₂, hU₂⟩
  have hrank : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) U₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hU₂
    have he : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂ := e.finrank_eq
    omega
  let eU : U₁ ≃ₗ[ZMod 2] U₂ := LinearEquiv.ofFinrankEq U₁ U₂ hrank
  let p₁ : (W₁ × U₁) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := Submodule.prodEquivOfIsCompl W₁ U₁ hU₁
  let p₂ : (W₂ × U₂) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := Submodule.prodEquivOfIsCompl W₂ U₂ hU₂
  let E : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    p₁.symm.trans ((e.prodCongr eU).trans p₂)
  refine ⟨E, fun w => ?_⟩
  have h1 : p₁.symm w.1 = (w, 0) := Submodule.prodEquivOfIsCompl_symm_apply_left W₁ U₁ hU₁ w
  simp [E, h1, p₂]

private theorem zmod2_cases_ce (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private theorem zmod2_add_self_ce (c : ZMod 2) : c + c = 0 := by revert c; decide

private theorem natCard_submodule_eq_pow_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (S : Submodule (ZMod 2) V) :
    Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
  let _inst : Fintype S := Fintype.ofFinite S
  rw [@Nat.card_eq_fintype_card S _inst,
    @Module.card_eq_pow_finrank (ZMod 2) S _ _ _ _ _inst, ZMod.card]

/-- Adding a control wire preserves and reflects `AffineConjugate` for ALL $m$-qubit permutations!
-/
theorem affineConjugate_controlledPerm_iff {m : ℕ} (Q₁ Q₂ : Equiv.Perm (Fin m → Bool)) :
    AffineConjugate (controlledPerm Q₁) (controlledPerm Q₂) ↔ AffineConjugate Q₁ Q₂ := by
  constructor
  · intro hconj
    by_cases hempty : permSupport Q₂ = ∅
    · have hQ2 : Q₂ = 1 := (permSupport_eq_empty_iff Q₂).mp hempty
      have hctrl2 : controlledPerm Q₂ = 1 := by rw [hQ2, controlledPerm_one]
      rcases (affineConjugate_iff _ _).mp hconj with ⟨A, _, hEq⟩
      rw [hctrl2, mul_one, mul_inv_cancel] at hEq
      have hQ1 : Q₁ = 1 := by
        apply Equiv.ext; intro v; ext j
        have h := congr_arg (fun σ : Equiv.Perm (Fin (m + 1) → Bool) =>
          σ (Fin.cons true v) j.succ) hEq
        rw [controlledPerm_apply_succ] at h
        have htv : Fin.tail (Fin.cons (α := fun _ => Bool) true v) = v := Fin.tail_cons _ _
        simpa [htv] using h
      rw [hQ1, hQ2]; exact (affineConjugate_equivalence m).refl 1
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨x₀, hx₀⟩
      rcases (affineConjugate_iff _ _).mp hconj with ⟨A, hA, hEq⟩
      -- `A` maps `permSupport (controlledPerm Q₂)` onto `permSupport (controlledPerm Q₁)`
      have hA_supp : ∀ x ∈ permSupport Q₂,
          (A (Fin.cons true x)) 0 = true ∧ Fin.tail (A (Fin.cons true x)) ∈ permSupport Q₁ := by
        intro x hx
        have hmem2 : Fin.cons true x ∈ permSupport (controlledPerm Q₂) := by
          rw [mem_permSupport_iff] at hx ⊢
          intro hfix; apply hx
          ext j
          have hj := congr_fun hfix j.succ
          rw [controlledPerm_apply_succ] at hj
          have htv : Fin.tail (Fin.cons (α := fun _ => Bool) true x) = x := Fin.tail_cons _ _
          simpa [htv] using hj
        have hmem1 : A (Fin.cons true x) ∈ permSupport (controlledPerm Q₁) := by
          rw [mem_permSupport_iff, hEq]
          intro hfix
          change A (controlledPerm Q₂ (A⁻¹ (A (Fin.cons true x)))) = A (Fin.cons true x) at hfix
          have hinv : A⁻¹ (A (Fin.cons true x)) = Fin.cons true x := by simp [Equiv.Perm.inv_def]
          rw [hinv] at hfix
          exact (mem_permSupport_iff.mp hmem2) (A.injective hfix)
        have h0 : (A (Fin.cons true x)) 0 = true :=
          (const_row_zero_iff_controlledPerm (controlledPerm Q₁)).mpr ⟨Q₁, rfl⟩ _ hmem1
        refine ⟨h0, ?_⟩
        rw [mem_permSupport_iff] at hmem1 ⊢
        intro hfix; apply hmem1
        ext i; refine Fin.cases ?_ ?_ i
        · rw [controlledPerm_apply_zero]
        · intro j; rw [controlledPerm_apply_succ, h0]; simp [hfix, Fin.tail]
      rcases (mem_affinePermSubgroup_iff_exists_gl A).mp hA with ⟨M, b, hMb⟩
      let y₀ : Fin m → Bool := Fin.tail (A (Fin.cons true x₀))
      let W₂ : Submodule (ZMod 2) (Fin m → ZMod 2) :=
        Submodule.span (ZMod 2) ((permSupport Q₂).image (fun x => boolToZMod2Vec (x + x₀)) : Set _)
      let W₁ : Submodule (ZMod 2) (Fin m → ZMod 2) :=
        Submodule.span (ZMod 2) ((permSupport Q₁).image (fun y => boolToZMod2Vec (y + y₀)) : Set _)
      -- Linear map `L : (Fin m → ZMod 2) →ₗ (Fin m → ZMod 2)` given by tail of `M *ᵥ (0, ·)`
      let L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun v => Fin.tail ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) *ᵥ
            Fin.cons (α := fun _ => ZMod 2) 0 v)
          map_add' := fun u v => by
            have hcons : Fin.cons (α := fun _ => ZMod 2) 0 (u + v) =
                Fin.cons (α := fun _ => ZMod 2) 0 u + Fin.cons (α := fun _ => ZMod 2) 0 v := by
              ext i; refine Fin.cases ?_ ?_ i <;> simp
            rw [hcons, Matrix.mulVec_add]; rfl
          map_smul' := fun r v => by
            have hcons : Fin.cons (α := fun _ => ZMod 2) 0 (r • v) =
                r • Fin.cons (α := fun _ => ZMod 2) 0 v := by
              ext i; refine Fin.cases ?_ ?_ i <;> simp
            rw [hcons, Matrix.mulVec_smul]; rfl }
      have hL_gen : ∀ x ∈ permSupport Q₂,
          L (boolToZMod2Vec (x + x₀)) = boolToZMod2Vec (Fin.tail (A (Fin.cons true x)) + y₀) := by
        intro x hx
        have hcons : Fin.cons (α := fun _ => ZMod 2) 0 (boolToZMod2Vec (x + x₀)) =
            boolToZMod2Vec (Fin.cons true x) + boolToZMod2Vec (Fin.cons true x₀) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp only [Fin.cons_zero, Pi.add_apply, boolToZMod2Vec_apply]
            exact (zmod2_add_self_ce _).symm
          · intro j
            simp only [Fin.cons_succ, Pi.add_apply, map_add, boolToZMod2Vec_apply]
        have hM_sum : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) *ᵥ
              Fin.cons (α := fun _ => ZMod 2) 0 (boolToZMod2Vec (x + x₀)) =
            boolToZMod2Vec (A (Fin.cons true x)) + boolToZMod2Vec (A (Fin.cons true x₀)) := by
          rw [hcons, Matrix.mulVec_add, hMb, hMb]
          have hbb : boolToZMod2Vec b + boolToZMod2Vec b = 0 := by
            rw [← map_add, Cslib.BitString.add_self, map_zero]
          calc (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x) +
                (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x₀)
              = (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x) +
                (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x₀) +
                (boolToZMod2Vec b + boolToZMod2Vec b) := by rw [hbb, add_zero]
            _ = _ := by abel
        ext j
        change ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) *ᵥ
          Fin.cons (α := fun _ => ZMod 2) 0 (boolToZMod2Vec (x + x₀))) j.succ = _
        rw [hM_sum]
        simp only [y₀, Pi.add_apply, map_add, boolToZMod2Vec_apply, Fin.tail]
      have hL_head0 : ∀ w ∈ W₂,
          ((M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) *ᵥ
            Fin.cons (α := fun _ => ZMod 2) 0 w) 0 = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro u hu
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
          have hcons : Fin.cons (α := fun _ => ZMod 2) 0 (boolToZMod2Vec (x + x₀)) =
              boolToZMod2Vec (Fin.cons true x) + boolToZMod2Vec (Fin.cons true x₀) := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp only [Fin.cons_zero, Pi.add_apply, boolToZMod2Vec_apply]
              exact (zmod2_add_self_ce _).symm
            · intro j
              simp only [Fin.cons_succ, Pi.add_apply, map_add, boolToZMod2Vec_apply]
          have hM_sum : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) *ᵥ
                Fin.cons (α := fun _ => ZMod 2) 0 (boolToZMod2Vec (x + x₀)) =
              boolToZMod2Vec (A (Fin.cons true x)) + boolToZMod2Vec (A (Fin.cons true x₀)) := by
            rw [hcons, Matrix.mulVec_add, hMb, hMb]
            have hbb : boolToZMod2Vec b + boolToZMod2Vec b = 0 := by
              rw [← map_add, Cslib.BitString.add_self, map_zero]
            calc (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x) +
                  (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x₀)
                = (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x) +
                  (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (Fin.cons true x₀) +
                  (boolToZMod2Vec b + boolToZMod2Vec b) := by rw [hbb, add_zero]
              _ = _ := by abel
          rw [hM_sum, Pi.add_apply]
          have h1 := (hA_supp x hx).1
          have h2 := (hA_supp x₀ hx₀).1
          simp only [boolToZMod2Vec_apply, h1, h2]
          exact zmod2_add_self_ce _
        · have h0 : Fin.cons (α := fun _ => ZMod 2) 0 (0 : Fin m → ZMod 2) = 0 := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp
          rw [h0, Matrix.mulVec_zero]; rfl
        · intro u v _ _ hu hv
          have hcons : Fin.cons (α := fun _ => ZMod 2) 0 (u + v) =
              Fin.cons (α := fun _ => ZMod 2) 0 u + Fin.cons (α := fun _ => ZMod 2) 0 v := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp
          rw [hcons, Matrix.mulVec_add, Pi.add_apply, hu, hv, add_zero]
        · intro r u _ hu
          have hcons : Fin.cons (α := fun _ => ZMod 2) 0 (r • u) =
              r • Fin.cons (α := fun _ => ZMod 2) 0 u := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp
          rw [hcons, Matrix.mulVec_smul, Pi.smul_apply, hu, smul_zero]
      have hL_maps : ∀ w ∈ W₂, L w ∈ W₁ := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro u hu
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
          rw [hL_gen x hx]
          exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨Fin.tail (A (Fin.cons true x)), (hA_supp x hx).2, rfl⟩))
        · simp
        · intro u v _ _ hu hv; rw [map_add]; exact W₁.add_mem hu hv
        · intro r u _ hu; rw [map_smul]; exact W₁.smul_mem r hu
      let L_res : W₂ →ₗ[ZMod 2] W₁ := LinearMap.codRestrict W₁ (L.comp W₂.subtype)
        (fun w => hL_maps w.1 w.2)
      have hL_inj : Function.Injective L_res := by
        intro w₁ w₂ h
        have hval : L (w₁.1 - w₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val h
        have hmem : w₁.1 - w₂.1 ∈ W₂ := W₂.sub_mem w₁.2 w₂.2
        have h0 : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) *ᵥ
            Fin.cons (α := fun _ => ZMod 2) 0 (w₁.1 - w₂.1) = 0 := by
          ext i; refine Fin.cases ?_ ?_ i
          · exact hL_head0 _ hmem
          · intro j; exact congr_fun hval j
        have hcons0 : Fin.cons (α := fun _ => ZMod 2) 0 (w₁.1 - w₂.1) = 0 := by
          have hm := congr_arg
            (((M⁻¹ : Matrix.GeneralLinearGroup _ (ZMod 2)).1 : Matrix _ _ (ZMod 2)) *ᵥ ·) h0
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hm
          have hmul : (M⁻¹ : Matrix.GeneralLinearGroup _ (ZMod 2)).1 * M.1 = 1 :=
            congr_arg Units.val (inv_mul_cancel M)
          rw [hmul, Matrix.one_mulVec] at hm
          exact hm
        apply Subtype.ext
        rw [← sub_eq_zero]
        ext j; simpa using congr_fun hcons0 j.succ
      have hL_surj : Function.Surjective L_res := by
        have hrange : LinearMap.range L_res = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨v, hv⟩ _
          have hspan : ∀ u ∈ W₁, ∃ w ∈ W₂, L w = u := by
            intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · intro z hz
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y, hy, rfl⟩
              have hmem1 : Fin.cons true y ∈ permSupport (controlledPerm Q₁) := by
                rw [mem_permSupport_iff] at hy ⊢
                intro hfix; apply hy
                ext j
                have hj := congr_fun hfix j.succ
                rw [controlledPerm_apply_succ] at hj
                have htv : Fin.tail (Fin.cons (α := fun _ => Bool) true y) = y := Fin.tail_cons _ _
                simpa [htv] using hj
              have hmem2 : A⁻¹ (Fin.cons true y) ∈ permSupport (controlledPerm Q₂) := by
                rw [mem_permSupport_iff] at hmem1 ⊢
                intro hfix; apply hmem1
                rw [hEq]
                change A (controlledPerm Q₂ (A⁻¹ (Fin.cons true y))) = Fin.cons true y
                rw [hfix]; simp [Equiv.Perm.inv_def]
              have h0 : (A⁻¹ (Fin.cons true y)) 0 = true :=
                (const_row_zero_iff_controlledPerm (controlledPerm Q₂)).mpr ⟨Q₂, rfl⟩ _ hmem2
              let x := Fin.tail (A⁻¹ (Fin.cons true y))
              have hx_mem : x ∈ permSupport Q₂ := by
                rw [mem_permSupport_iff] at hmem2 ⊢
                intro hfix; apply hmem2
                ext i; refine Fin.cases ?_ ?_ i
                · rw [controlledPerm_apply_zero]
                · intro j; rw [controlledPerm_apply_succ, h0]
                  change Q₂ x j = x j
                  rw [hfix]
              have hAx : A (Fin.cons true x) = Fin.cons true y := by
                have hrec : Fin.cons true x = A⁻¹ (Fin.cons true y) := by
                  simpa [x, h0] using Fin.cons_self_tail (A⁻¹ (Fin.cons true y))
                rw [hrec]; simp [Equiv.Perm.inv_def]
              refine ⟨boolToZMod2Vec (x + x₀), Submodule.subset_span (Finset.mem_coe.mpr
                (Finset.mem_image.mpr ⟨x, hx_mem, rfl⟩)), ?_⟩
              rw [hL_gen x hx_mem, hAx]
              have htv : Fin.tail (Fin.cons (α := fun _ => Bool) true y) = y := Fin.tail_cons _ _
              rw [htv]
            · exact ⟨0, W₂.zero_mem, map_zero L⟩
            · rintro u₁ u₂ _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
              exact ⟨w₁ + w₂, W₂.add_mem hw₁ hw₂, map_add L w₁ w₂⟩
            · rintro r u₁ _ ⟨w₁, hw₁, rfl⟩
              exact ⟨r • w₁, W₂.smul_mem r hw₁, map_smul L r w₁⟩
          rcases hspan v hv with ⟨w, hw, hLw⟩
          exact ⟨⟨w, hw⟩, Subtype.ext hLw⟩
        intro y
        have hy : y ∈ LinearMap.range L_res := by rw [hrange]; trivial
        exact LinearMap.mem_range.mp hy
      let eW : W₂ ≃ₗ[ZMod 2] W₁ := LinearEquiv.ofBijective L_res ⟨hL_inj, hL_surj⟩
      rcases exists_linearEquiv_extending eW with ⟨E, hE⟩
      let B_mat : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
        ⟨LinearMap.toMatrix' E.toLinearMap, LinearMap.toMatrix' E.symm.toLinearMap, by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id], by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id]⟩
      let shift : Fin m → Bool :=
        boolToZMod2Vec.symm (E (boolToZMod2Vec x₀)) + y₀
      let α : Equiv.Perm (Fin m → Bool) := glToAffinePerm B_mat shift
      have hα_mem : α ∈ affinePermSubgroup m := glToAffinePerm_mem B_mat shift
      have hα_apply : ∀ x : Fin m → Bool,
          α x = boolToZMod2Vec.symm (E (boolToZMod2Vec (x + x₀))) + y₀ := by
        intro x
        apply boolToZMod2Vec.injective
        simp only [α, glToAffinePerm_apply, B_mat, shift, map_add,
          AddEquiv.apply_symm_apply, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
        abel
      have hα_supp : ∀ x ∈ permSupport Q₂, α x = Fin.tail (A (Fin.cons true x)) := by
        intro x hx
        have hmem : boolToZMod2Vec (x + x₀) ∈ W₂ :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
        rw [hα_apply x, hE ⟨boolToZMod2Vec (x + x₀), hmem⟩]
        change boolToZMod2Vec.symm (L (boolToZMod2Vec (x + x₀))) + y₀ = _
        rw [hL_gen x hx, AddEquiv.symm_apply_apply, Cslib.BitString.add_cancel_right]
      refine (affineConjugate_iff _ _).mpr ⟨α, hα_mem, Equiv.ext fun y => ?_⟩
      -- Prove `Q₁ y = α (Q₂ (α⁻¹ y))`, equivalently `Q₁ (α x) = α (Q₂ x)` for `x = α⁻¹ y`
      suffices hinter : ∀ x : Fin m → Bool, Q₁ (α x) = α (Q₂ x) by
        have h := hinter (α⁻¹ y)
        simpa [Equiv.Perm.inv_def] using h
      intro x
      by_cases hx : x ∈ permSupport Q₂
      · have hQx : Q₂ x ∈ permSupport Q₂ := by
          rw [mem_permSupport_iff] at hx ⊢
          exact fun h => hx (Q₂.injective h)
        rw [hα_supp x hx, hα_supp (Q₂ x) hQx]
        have h0 : (A (Fin.cons true x)) 0 = true := (hA_supp x hx).1
        have hstep := congr_arg (fun σ : Equiv.Perm (Fin (m + 1) → Bool) =>
          Fin.tail (σ (A (Fin.cons true x)))) hEq
        have hL : Fin.tail (controlledPerm Q₁ (A (Fin.cons true x))) =
            Q₁ (Fin.tail (A (Fin.cons true x))) := by
          ext j; simp only [Fin.tail]; rw [controlledPerm_apply_succ, h0]; rfl
        have hR : Fin.tail ((A * controlledPerm Q₂ * A⁻¹) (A (Fin.cons true x))) =
            Fin.tail (A (Fin.cons true (Q₂ x))) := by
          change Fin.tail (A (controlledPerm Q₂ (A⁻¹ (A (Fin.cons true x))))) = _
          have hinv : A⁻¹ (A (Fin.cons true x)) = Fin.cons true x := by simp [Equiv.Perm.inv_def]
          rw [hinv]
          have hctrl : controlledPerm Q₂ (Fin.cons true x) = Fin.cons true (Q₂ x) := by
            ext i; refine Fin.cases ?_ ?_ i
            · rw [controlledPerm_apply_zero]; rfl
            · intro j; rw [controlledPerm_apply_succ]
              have htv : Fin.tail (Fin.cons (α := fun _ => Bool) true x) = x := Fin.tail_cons _ _
              simp [htv]
          rw [hctrl]
        rw [hL, hR] at hstep
        exact hstep
      · have hQ2x : Q₂ x = x := by
          by_contra hne; exact hx (mem_permSupport_iff.mpr hne)
        rw [hQ2x]
        have hnot1 : α x ∉ permSupport Q₁ := by
          intro h1
          have hcard : (permSupport Q₁).card = (permSupport Q₂).card := by
            rw [← card_permSupport_controlledPerm Q₁, ← card_permSupport_controlledPerm Q₂,
              hEq, card_permSupport_conj]
          have himg_sub : (permSupport Q₂).image α ⊆ permSupport Q₁ := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
            rw [hα_supp u hu]; exact (hA_supp u hu).2
          have himg_eq : (permSupport Q₂).image α = permSupport Q₁ :=
            Finset.eq_of_subset_of_card_le himg_sub
              (by rw [Finset.card_image_of_injective _ α.injective, hcard])
          rw [← himg_eq] at h1
          rcases Finset.mem_image.mp h1 with ⟨u, hu, hux⟩
          exact hx (α.injective hux ▸ hu)
        by_contra hne; exact hnot1 (mem_permSupport_iff.mpr hne)
  · intro hconj
    rcases (affineConjugate_iff Q₁ Q₂).mp hconj with ⟨A, hA, rfl⟩
    let A' : Equiv.Perm (Fin (m + 1) → Bool) :=
      { toFun := fun x => Fin.cons (x 0) (A (Fin.tail x))
        invFun := fun x => Fin.cons (x 0) (A⁻¹ (Fin.tail x))
        left_inv := fun x => by
          ext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [Fin.tail, Equiv.Perm.inv_def]
        right_inv := fun x => by
          ext i; refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [Fin.tail, Equiv.Perm.inv_def] }
    have hA' : A' ∈ affinePermSubgroup (m + 1) := by
      rw [mem_affinePermSubgroup_iff, isAffineMap_iff]
      intro x y; ext i; refine Fin.cases ?_ ?_ i
      · simp only [A', Equiv.coe_fn_mk, Pi.add_apply, Pi.zero_apply, Fin.cons_zero,
          bool_add_eq_xor]
        cases x 0 <;> cases y 0 <;> rfl
      · intro j
        have hAj := congr_fun ((isAffineMap_iff A).mp ((mem_affinePermSubgroup_iff A).mp hA)
          (Fin.tail x) (Fin.tail y)) j
        have h1 : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
        have h0 : Fin.tail (0 : Fin (m + 1) → Bool) = 0 := rfl
        simp only [A', Equiv.coe_fn_mk, Pi.add_apply, Pi.zero_apply, Fin.cons_succ]
        rw [h1, h0]
        exact hAj
    refine (affineConjugate_iff _ _).mpr ⟨A', hA', Equiv.ext fun x => ?_⟩
    cases hx0 : x 0
    · ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero]
        change x 0 = (A' (controlledPerm Q₂ (A'⁻¹ x))) 0
        have hA'0 : ∀ z, A' z 0 = z 0 := fun _ => rfl
        have hA'i0 : ∀ z, A'⁻¹ z 0 = z 0 := fun _ => rfl
        rw [hA'0, controlledPerm_apply_zero, hA'i0]
      · intro j; rw [controlledPerm_apply_succ, hx0]
        change _ = (A' (controlledPerm Q₂ (A'⁻¹ x))) j.succ
        have hA'i0 : A'⁻¹ x 0 = false := hx0
        have h1 : A' (controlledPerm Q₂ (A'⁻¹ x)) j.succ =
            A (Fin.tail (controlledPerm Q₂ (A'⁻¹ x))) j := rfl
        rw [h1]
        have h2 : Fin.tail (controlledPerm Q₂ (A'⁻¹ x)) = A⁻¹ (Fin.tail x) := by
          ext k; simp only [Fin.tail]; rw [controlledPerm_apply_succ, hA'i0]; rfl
        rw [h2]; simp [Equiv.Perm.inv_def, Fin.tail]
    · ext i; refine Fin.cases ?_ ?_ i
      · rw [controlledPerm_apply_zero]
        change x 0 = (A' (controlledPerm Q₂ (A'⁻¹ x))) 0
        have hA'0 : ∀ z, A' z 0 = z 0 := fun _ => rfl
        have hA'i0 : ∀ z, A'⁻¹ z 0 = z 0 := fun _ => rfl
        rw [hA'0, controlledPerm_apply_zero, hA'i0]
      · intro j; rw [controlledPerm_apply_succ, hx0]
        change _ = (A' (controlledPerm Q₂ (A'⁻¹ x))) j.succ
        have hA'i0 : A'⁻¹ x 0 = true := hx0
        have h1 : A' (controlledPerm Q₂ (A'⁻¹ x)) j.succ =
            A (Fin.tail (controlledPerm Q₂ (A'⁻¹ x))) j := rfl
        rw [h1]
        have h2 : Fin.tail (controlledPerm Q₂ (A'⁻¹ x)) = Q₂ (A⁻¹ (Fin.tail x)) := by
          ext k; simp only [Fin.tail]; rw [controlledPerm_apply_succ, hA'i0]; rfl
        rw [h2]; rfl

/-- Any non-identity affine permutation on $m$ qubits fixes at most $2^{m-1}$ points. -/
theorem card_fixedPoints_affine_le {m : ℕ} {T : Equiv.Perm (Fin m → Bool)}
    (hT : T ∈ affinePermSubgroup m) (hne : T ≠ 1) :
    (Finset.univ.filter (fun x : Fin m → Bool => T x = x)).card ≤ 2 ^ (m - 1) := by
  rcases (mem_affinePermSubgroup_iff_exists_gl T).mp hT with ⟨M, b, hMb⟩
  let D : Matrix (Fin m) (Fin m) (ZMod 2) := (M : Matrix (Fin m) (Fin m) (ZMod 2)) - 1
  by_cases hD0 : D = 0
  · have hM1 : (M : Matrix (Fin m) (Fin m) (ZMod 2)) = 1 := sub_eq_zero.mp hD0
    have hb0 : b ≠ 0 := by
      intro hb; subst hb; apply hne; apply Equiv.ext; intro x
      apply boolToZMod2Vec.injective
      rw [hMb, hM1, Matrix.one_mulVec, map_zero, add_zero]; rfl
    have hempty : Finset.univ.filter (fun x : Fin m → Bool => T x = x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hfix
      have h1 := congr_arg boolToZMod2Vec hfix
      rw [hMb, hM1, Matrix.one_mulVec] at h1
      have h2 := congr_arg (boolToZMod2Vec x + ·) h1
      have hself : boolToZMod2Vec x + boolToZMod2Vec x = 0 := by
        rw [← map_add, Cslib.BitString.add_self, map_zero]
      rw [← add_assoc, hself, zero_add] at h2
      exact hb0 (boolToZMod2Vec.injective (h2.trans (map_zero _).symm))
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hex : ∃ i j : Fin m, D i j ≠ 0 := by
      by_contra hall; push Not at hall; apply hD0; ext i j; exact hall i j
    rcases hex with ⟨i, j, hij⟩
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
    -- Row `i` of `D` gives a nonzero linear functional `φ` with `ker φ` of size `2^(m-1)`
    let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => (D *ᵥ v) i
        map_add' := fun u v => by rw [Matrix.mulVec_add, Pi.add_apply]
        map_smul' := fun r v => by rw [Matrix.mulVec_smul, Pi.smul_apply]; rfl }
    have hφ_surj : Function.Surjective φ := by
      have h1 : φ (Pi.single j 1) = D i j := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hDij1 : D i j = 1 := (zmod2_cases_ce (D i j)).resolve_left hij
      intro y
      rcases zmod2_cases_ce y with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨Pi.single j 1, h1.trans hDij1⟩
    have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker φ) = m - 1 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
      rw [hrange, finrank_top] at hnull
      have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
      have h2 : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp
      omega
    have hker_card : Nat.card (LinearMap.ker φ) = 2 ^ (m - 1) := by
      rw [natCard_submodule_eq_pow_finrank, hker_rank]
    let Fix := Finset.univ.filter (fun x : Fin m → Bool => T x = x)
    rcases Fix.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
    · change Fix.card ≤ 2 ^ (m - 1)
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hx₀_fix : T x₀ = x₀ := (Finset.mem_filter.mp hx₀).2
      have hmap : ∀ x ∈ Fix, boolToZMod2Vec (x + x₀) ∈ LinearMap.ker φ := by
        intro x hx
        have hxf : T x = x := (Finset.mem_filter.mp hx).2
        rw [LinearMap.mem_ker]
        have hDx : D *ᵥ boolToZMod2Vec (x + x₀) = 0 := by
          have h1 : (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x + boolToZMod2Vec b =
              boolToZMod2Vec x := by rw [← hMb, hxf]
          have h2 : (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x₀ + boolToZMod2Vec b =
              boolToZMod2Vec x₀ := by rw [← hMb, hx₀_fix]
          have hsum := congr_arg₂ (· + ·) h1 h2
          have hbb : boolToZMod2Vec b + boolToZMod2Vec b = 0 := by
            rw [← map_add, Cslib.BitString.add_self, map_zero]
          have hMdiff : (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec (x + x₀) =
              boolToZMod2Vec (x + x₀) := by
            rw [map_add, Matrix.mulVec_add]
            calc (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x +
                  (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x₀
                = ((M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x + boolToZMod2Vec b) +
                  ((M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x₀ + boolToZMod2Vec b) := by
                    have h3 : ((M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x + boolToZMod2Vec b) +
                      ((M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x₀ + boolToZMod2Vec b) =
                      (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x +
                      (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x₀ +
                      (boolToZMod2Vec b + boolToZMod2Vec b) := by abel
                    rw [h3, hbb, add_zero]
              _ = boolToZMod2Vec x + boolToZMod2Vec x₀ := hsum
          simp only [D, Matrix.sub_mulVec, Matrix.one_mulVec, hMdiff, sub_self]
        change (D *ᵥ boolToZMod2Vec (x + x₀)) i = 0
        rw [hDx]; rfl
      let f : { x // x ∈ Fix } → LinearMap.ker φ := fun x =>
        ⟨boolToZMod2Vec (x.1 + x₀), hmap x.1 x.2⟩
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ h
        have hv := boolToZMod2Vec.injective (congr_arg Subtype.val h)
        apply Subtype.ext
        have := congr_arg (· + x₀) hv
        simpa [Cslib.BitString.add_cancel_right] using this
      have hle : Nat.card { x // x ∈ Fix } ≤ Nat.card (LinearMap.ker φ) :=
        Nat.card_le_card_of_injective f hf_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hker_card] at hle
      exact hle

/-- Two-sided affine equivalence coincides with affine conjugacy for all length-$k$ cycle
structures on $m \ge k$ qubits! -/
theorem affineEquiv_iff_affineConjugate_of_card_support_le {m k : ℕ}
    {P₁ P₂ : Equiv.Perm (Fin m → Bool)}
    (hk₁ : (permSupport P₁).card = k) (hk₂ : (permSupport P₂).card = k) (hmk : k ≤ m) :
    AffineEquiv P₁ P₂ ↔ AffineConjugate P₁ P₂ := by
  refine ⟨?_, affineConjugate_imp_affineEquiv⟩
  intro hAE
  rcases (affineEquiv_iff P₁ P₂).mp hAE with ⟨L, hL, R, hR, hEq⟩
  let T : Equiv.Perm (Fin m → Bool) := L * R
  have hT : T ∈ affinePermSubgroup m := (affinePermSubgroup m).mul_mem hL hR
  by_cases hT1 : T = 1
  · have hRinv : R = L⁻¹ := eq_inv_of_mul_eq_one_right hT1
    exact (affineConjugate_iff P₁ P₂).mpr ⟨L, hL, hRinv ▸ hEq⟩
  · -- Non-identity `T` fixes everything outside `permSupport P₁ ∪ (permSupport P₂).image R⁻¹`
    let U : Finset (Fin m → Bool) := permSupport P₁ ∪ (permSupport P₂).image (fun y => R⁻¹ y)
    have hfix_sub : Uᶜ ⊆ Finset.univ.filter (fun x => T x = x) := by
      intro x hx
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      have hP1 : P₁ x = x := by
        by_contra hne; exact hx.1 (mem_permSupport_iff.mpr hne)
      have hP2 : P₂ (R x) = R x := by
        by_contra hne
        apply hx.2
        exact Finset.mem_image.mpr ⟨R x, mem_permSupport_iff.mpr hne, by simp [Equiv.Perm.inv_def]⟩
      change L (R x) = x
      rw [← hP2]
      have hstep := congr_arg (fun σ : Equiv.Perm (Fin m → Bool) => σ x) hEq
      simpa [hP1] using hstep.symm
    have hU_le : U.card ≤ 2 * k := by
      calc U.card ≤ (permSupport P₁).card + ((permSupport P₂).image (fun y => R⁻¹ y)).card :=
            Finset.card_union_le _ _
        _ = k + k := by rw [hk₁, Finset.card_image_of_injective _ R⁻¹.injective, hk₂]
        _ = 2 * k := by omega
    have hfix_le : (Finset.univ.filter (fun x => T x = x)).card ≤ 2 ^ (m - 1) :=
      card_fixedPoints_affine_le hT hT1
    have hUc_card : Uᶜ.card = 2 ^ m - U.card := by
      rw [Finset.card_compl, Fintype.card_pi]
      simp
    have hUc_le : 2 ^ m - U.card ≤ 2 ^ (m - 1) := by
      rw [← hUc_card]
      exact (Finset.card_le_card hfix_sub).trans hfix_le
    have hpow_le : 2 ^ m ≤ 4 * k := by
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        subst hm'
        apply hT1; apply Equiv.ext; intro x; ext i; exact Fin.elim0 i
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      omega
    -- Check `k`: cannot be 0, 1, or ≥ 5 (since `4 * k < 2 ^ k ≤ 2 ^ m` for `k ≥ 5`)!
    have hk_ne0 : k ≠ 0 := by
      intro hk0; subst hk0
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      omega
    have hk_ne1 : k ≠ 1 := fun hk1 => card_permSupport_ne_one P₁ (hk₁.trans hk1)
    have hk_le4 : k ≤ 4 := by
      by_contra hgt
      have hk5 : 5 ≤ k := by omega
      have h4k_lt : ∀ t : ℕ, 5 ≤ t → 4 * t < 2 ^ t := by
        intro t ht
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
        induction d with
        | zero => norm_num
        | succ d ih =>
          have h1 := ih (by omega)
          have h2 : 2 ^ (d + 1 + 5) = 2 * 2 ^ (d + 5) := by
            rw [show d + 1 + 5 = (d + 5) + 1 by omega, pow_succ']
          omega
      have hlt : 4 * k < 2 ^ m :=
        lt_of_lt_of_le (h4k_lt k hk5) (Nat.pow_le_pow_right (by omega) hmk)
      omega
    -- Remaining cases: `k = 2`, `k = 3`, or `k = 4` (with `m = 4`)
    have hcases : k = 2 ∨ k = 3 ∨ (k = 4 ∧ m = 4) := by
      by_cases h4 : k = 4
      · right; right; refine ⟨h4, ?_⟩
        by_contra hmne
        have hm5 : 5 ≤ m := by omega
        have h32 : 32 ≤ 2 ^ m := by
          calc 32 = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm5
        omega
      · omega
    rcases hcases with rfl | rfl | ⟨rfl, rfl⟩
    · -- `k = 2`: both `P₁` and `P₂` are transpositions; any two transpositions are affine-conjugate
      rcases Finset.card_eq_two.mp hk₁ with ⟨a₁, b₁, hab₁, hS₁⟩
      rcases Finset.card_eq_two.mp hk₂ with ⟨a₂, b₂, hab₂, hS₂⟩
      have hP1_swap : P₁ a₁ = b₁ ∧ P₁ b₁ = a₁ := by
        have ha : a₁ ∈ permSupport P₁ := hS₁ ▸ Finset.mem_insert_self a₁ {b₁}
        have hb : b₁ ∈ permSupport P₁ :=
          hS₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
        have hPa : P₁ a₁ ∈ permSupport P₁ :=
          mem_permSupport_iff.mpr fun h => (mem_permSupport_iff.mp ha) (P₁.injective h)
        have hPb : P₁ b₁ ∈ permSupport P₁ :=
          mem_permSupport_iff.mpr fun h => (mem_permSupport_iff.mp hb) (P₁.injective h)
        rw [hS₁, Finset.mem_insert, Finset.mem_singleton] at hPa hPb
        exact ⟨hPa.resolve_left (mem_permSupport_iff.mp ha),
          hPb.resolve_right (mem_permSupport_iff.mp hb)⟩
      have hP2_swap : P₂ a₂ = b₂ ∧ P₂ b₂ = a₂ := by
        have ha : a₂ ∈ permSupport P₂ := hS₂ ▸ Finset.mem_insert_self a₂ {b₂}
        have hb : b₂ ∈ permSupport P₂ :=
          hS₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
        have hPa : P₂ a₂ ∈ permSupport P₂ :=
          mem_permSupport_iff.mpr fun h => (mem_permSupport_iff.mp ha) (P₂.injective h)
        have hPb : P₂ b₂ ∈ permSupport P₂ :=
          mem_permSupport_iff.mpr fun h => (mem_permSupport_iff.mp hb) (P₂.injective h)
        rw [hS₂, Finset.mem_insert, Finset.mem_singleton] at hPa hPb
        exact ⟨hPa.resolve_left (mem_permSupport_iff.mp ha),
          hPb.resolve_right (mem_permSupport_iff.mp hb)⟩
      let v₂ : Fin m → ZMod 2 := boolToZMod2Vec (b₂ + a₂)
      let v₁ : Fin m → ZMod 2 := boolToZMod2Vec (b₁ + a₁)
      have hv₂ : v₂ ≠ 0 := by
        intro h; apply hab₂
        have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
        have := congr_arg (· + a₂) h0
        simpa [Cslib.BitString.add_cancel_right] using this.symm
      have hv₁ : v₁ ≠ 0 := by
        intro h; apply hab₁
        have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
        have := congr_arg (· + a₁) h0
        simpa [Cslib.BitString.add_cancel_right] using this.symm
      let W₂ := Submodule.span (ZMod 2) {v₂}
      let W₁ := Submodule.span (ZMod 2) {v₁}
      have hfin2 : Module.finrank (ZMod 2) W₂ = 1 := finrank_span_singleton hv₂
      have hfin1 : Module.finrank (ZMod 2) W₁ = 1 := finrank_span_singleton hv₁
      let eW : W₂ ≃ₗ[ZMod 2] W₁ := LinearEquiv.ofFinrankEq W₂ W₁ (hfin2.trans hfin1.symm)
      have heW_v2 : (eW ⟨v₂, Submodule.subset_span (Set.mem_singleton v₂)⟩).1 = v₁ := by
        have hne0 : eW ⟨v₂, Submodule.subset_span (Set.mem_singleton v₂)⟩ ≠ 0 := by
          intro h0; exact hv₂ (congr_arg Subtype.val (eW.injective (h0.trans (map_zero eW).symm)))
        rcases Submodule.mem_span_singleton.mp (eW ⟨v₂, _⟩).2 with ⟨r, hr⟩
        rcases zmod2_cases_ce r with rfl | rfl
        · exfalso; rw [zero_smul] at hr; exact hne0 (Subtype.ext hr.symm)
        · rw [one_smul] at hr; exact hr.symm
      rcases exists_linearEquiv_extending eW with ⟨E, hE⟩
      let M_mat : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
        ⟨LinearMap.toMatrix' E.toLinearMap, LinearMap.toMatrix' E.symm.toLinearMap, by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id], by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id]⟩
      let sh : Fin m → Bool := boolToZMod2Vec.symm (E (boolToZMod2Vec a₂)) + a₁
      let α : Equiv.Perm (Fin m → Bool) := glToAffinePerm M_mat sh
      have hα_apply : ∀ x : Fin m → Bool,
          α x = boolToZMod2Vec.symm (E (boolToZMod2Vec (x + a₂))) + a₁ := by
        intro x; apply boolToZMod2Vec.injective
        simp only [α, glToAffinePerm_apply, M_mat, sh, map_add,
          AddEquiv.apply_symm_apply, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
        abel
      have hαa : α a₂ = a₁ := by simp [hα_apply, Cslib.BitString.add_self]
      have hαb : α b₂ = b₁ := by
        rw [hα_apply b₂, show boolToZMod2Vec (b₂ + a₂) = v₂ from rfl,
          hE ⟨v₂, Submodule.subset_span (Set.mem_singleton v₂)⟩, heW_v2]
        simp [v₁, Cslib.BitString.add_cancel_right]
      refine (affineConjugate_iff _ _).mpr ⟨α, glToAffinePerm_mem M_mat sh, Equiv.ext fun y => ?_⟩
      suffices hinter : ∀ x, P₁ (α x) = α (P₂ x) by simpa [Equiv.Perm.inv_def] using hinter (α⁻¹ y)
      intro x
      by_cases hxa : x = a₂
      · subst hxa; rw [hαa, hP1_swap.1, hP2_swap.1, hαb]
      · by_cases hxb : x = b₂
        · subst hxb; rw [hαb, hP1_swap.2, hP2_swap.2, hαa]
        · have hnot2 : x ∉ permSupport P₂ := by rw [hS₂]; simp [hxa, hxb]
          have hP2x : P₂ x = x := by by_contra h; exact hnot2 (mem_permSupport_iff.mpr h)
          have hnot1 : α x ∉ permSupport P₁ := by
            rw [hS₁]; simp [← hαa, ← hαb, α.injective.eq_iff, hxa, hxb]
          have hP1x : P₁ (α x) = α x := by by_contra h; exact hnot1 (mem_permSupport_iff.mpr h)
          rw [hP1x, hP2x]
    · -- `k = 3`: both `P₁` and `P₂` are 3-cycles; any two 3-cycles are affine-conjugate!
      have h3cycle : ∀ P : Equiv.Perm (Fin m → Bool), (permSupport P).card = 3 →
          ∃ a : Fin m → Bool, a ∈ permSupport P ∧ P a ≠ a ∧ P (P a) ≠ a ∧ P (P a) ≠ P a ∧
            P (P (P a)) = a ∧ permSupport P = {a, P a, P (P a)} := by
        intro P hcard
        rcases Finset.card_pos.mp (by omega : 0 < (permSupport P).card) with ⟨a, ha⟩
        have hPa_ne : P a ≠ a := mem_permSupport_iff.mp ha
        have hPa_mem : P a ∈ permSupport P :=
          mem_permSupport_iff.mpr fun h => hPa_ne (P.injective h)
        have hPPa_ne_Pa : P (P a) ≠ P a := fun h => hPa_ne (P.injective h)
        have hPPa_ne_a : P (P a) ≠ a := by
          intro h2
          -- If `P (P a) = a`, the third element `c` in `permSupport P` must map to itself!
          have hsub : ({a, P a} : Finset _) ⊆ permSupport P := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exacts [ha, hPa_mem]
          have hcard2 : ({a, P a} : Finset _).card = 2 := Finset.card_pair hPa_ne.symm
          have hsdiff : (permSupport P \ {a, P a}).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, hcard2]
            omega
          rcases hsdiff with ⟨c, hc⟩
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          have hPc_mem : P c ∈ permSupport P :=
            mem_permSupport_iff.mpr fun h => (mem_permSupport_iff.mp hc.1) (P.injective h)
          have hPc_ne_a : P c ≠ a := fun h => hc.2.2 (P.injective (h.trans h2.symm))
          have hPc_ne_Pa : P c ≠ P a := fun h => hc.2.1 (P.injective h)
          have hPc_ne_c : P c ≠ c := mem_permSupport_iff.mp hc.1
          have h4 : ({a, P a, c, P c} : Finset _).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hPc_ne_c.symm]
            · simp [Ne.symm hc.2.2, hPc_ne_Pa.symm]
            · simp [hPa_ne.symm, Ne.symm hc.2.1, hPc_ne_a.symm]
          have hsub4 : ({a, P a, c, P c} : Finset _) ⊆ permSupport P := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl; exacts [ha, hPa_mem, hc.1, hPc_mem]
          have := Finset.card_le_card hsub4
          omega
        have hPPa_mem : P (P a) ∈ permSupport P :=
          mem_permSupport_iff.mpr fun h => hPPa_ne_Pa (P.injective h)
        have hsub3 : ({a, P a, P (P a)} : Finset _) ⊆ permSupport P := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exacts [ha, hPa_mem, hPPa_mem]
        have hcard3 : ({a, P a, P (P a)} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hPPa_ne_Pa.symm]
          · simp [hPa_ne.symm, hPPa_ne_a.symm]
        have hEq3 : permSupport P = {a, P a, P (P a)} :=
          (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
        have hPPPa_mem : P (P (P a)) ∈ permSupport P :=
          mem_permSupport_iff.mpr fun h => hPPa_ne_Pa (P.injective (P.injective h))
        rw [hEq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hPPPa_mem
        have hPPPa : P (P (P a)) = a := by
          rcases hPPPa_mem with h | h | h
          · exact h
          · exact absurd (P.injective h) hPPa_ne_a
          · exact absurd (P.injective h) hPPa_ne_Pa
        exact ⟨a, ha, hPa_ne, hPPa_ne_a, hPPa_ne_Pa, hPPPa, hEq3⟩
      rcases h3cycle P₁ hk₁ with ⟨a₁, _, hPa₁, hPPa₁, hPPa₁', hPPPa₁, hS₁⟩
      rcases h3cycle P₂ hk₂ with ⟨a₂, _, hPa₂, hPPa₂, hPPa₂', hPPPa₂, hS₂⟩
      -- Map `u₂ = P₂ a₂ + a₂ ↦ u₁ = P₁ a₁ + a₁` and `w₂ = P₂² a₂ + a₂ ↦ w₁ = P₁² a₁ + a₁`
      let u₂ := boolToZMod2Vec (P₂ a₂ + a₂)
      let w₂ := boolToZMod2Vec (P₂ (P₂ a₂) + a₂)
      let u₁ := boolToZMod2Vec (P₁ a₁ + a₁)
      let w₁ := boolToZMod2Vec (P₁ (P₁ a₁) + a₁)
      have hlin2 : ∀ c₁ c₂ : ZMod 2, c₁ • u₂ + c₂ • w₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
        intro c₁ c₂ h
        rcases zmod2_cases_ce c₁ with rfl | rfl <;> rcases zmod2_cases_ce c₂ with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp only [zero_smul, one_smul, zero_add] at h
          exfalso; apply hPPa₂
          have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
          have := congr_arg (· + a₂) h0; simpa [Cslib.BitString.add_cancel_right] using this
        · simp only [zero_smul, one_smul, add_zero] at h
          exfalso; apply hPa₂
          have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
          have := congr_arg (· + a₂) h0; simpa [Cslib.BitString.add_cancel_right] using this
        · simp only [one_smul] at h
          exfalso; apply hPPa₂'
          have h0 := boolToZMod2Vec.injective ((map_add boolToZMod2Vec _ _).trans
            (h.trans (map_zero _).symm))
          have h1 : P₂ a₂ + P₂ (P₂ a₂) = 0 := by
            calc P₂ a₂ + P₂ (P₂ a₂) = P₂ a₂ + P₂ (P₂ a₂) + (a₂ + a₂) := by
                  rw [Cslib.BitString.add_self, add_zero]
              _ = (P₂ a₂ + a₂) + (P₂ (P₂ a₂) + a₂) := by abel
              _ = 0 := h0
          have := congr_arg (· + P₂ a₂) h1
          simpa [add_comm (P₂ a₂), Cslib.BitString.add_cancel_right] using this
      have hlin1 : ∀ c₁ c₂ : ZMod 2, c₁ • u₁ + c₂ • w₁ = 0 → c₁ = 0 ∧ c₂ = 0 := by
        intro c₁ c₂ h
        rcases zmod2_cases_ce c₁ with rfl | rfl <;> rcases zmod2_cases_ce c₂ with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp only [zero_smul, one_smul, zero_add] at h
          exfalso; apply hPPa₁
          have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
          have := congr_arg (· + a₁) h0; simpa [Cslib.BitString.add_cancel_right] using this
        · simp only [zero_smul, one_smul, add_zero] at h
          exfalso; apply hPa₁
          have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
          have := congr_arg (· + a₁) h0; simpa [Cslib.BitString.add_cancel_right] using this
        · simp only [one_smul] at h
          exfalso; apply hPPa₁'
          have h0 := boolToZMod2Vec.injective ((map_add boolToZMod2Vec _ _).trans
            (h.trans (map_zero _).symm))
          have h1 : P₁ a₁ + P₁ (P₁ a₁) = 0 := by
            calc P₁ a₁ + P₁ (P₁ a₁) = P₁ a₁ + P₁ (P₁ a₁) + (a₁ + a₁) := by
                  rw [Cslib.BitString.add_self, add_zero]
              _ = (P₁ a₁ + a₁) + (P₁ (P₁ a₁) + a₁) := by abel
              _ = 0 := h0
          have := congr_arg (· + P₁ a₁) h1
          simpa [add_comm (P₁ a₁), Cslib.BitString.add_cancel_right] using this
      let W₂ := Submodule.span (ZMod 2) ({u₂, w₂} : Set (Fin m → ZMod 2))
      let W₁ := Submodule.span (ZMod 2) ({u₁, w₁} : Set (Fin m → ZMod 2))
      let φ₂ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] W₂ :=
        { toFun := fun c => ⟨c 0 • u₂ + c 1 • w₂, W₂.add_mem
            (W₂.smul_mem _ (Submodule.subset_span (Set.mem_insert u₂ _)))
            (W₂.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₂ rfl)))⟩
          map_add' := fun c d => Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun r c => Subtype.ext (by simp [smul_add, mul_smul]) }
      let φ₁ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] W₁ :=
        { toFun := fun c => ⟨c 0 • u₁ + c 1 • w₁, W₁.add_mem
            (W₁.smul_mem _ (Submodule.subset_span (Set.mem_insert u₁ _)))
            (W₁.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₁ rfl)))⟩
          map_add' := fun c d => Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun r c => Subtype.ext (by simp [smul_add, mul_smul]) }
      have hφ₂_bij : Function.Bijective φ₂ := by
        refine ⟨fun c d h => ?_, fun ⟨v, hv⟩ => ?_⟩
        · have hsub : (c 0 - d 0) • u₂ + (c 1 - d 1) • w₂ = 0 := by
            have hv := congr_arg Subtype.val h
            simp only [φ₂, LinearMap.coe_mk, AddHom.coe_mk] at hv
            rw [sub_smul, sub_smul]
            calc c 0 • u₂ - d 0 • u₂ + (c 1 • w₂ - d 1 • w₂)
                = (c 0 • u₂ + c 1 • w₂) - (d 0 • u₂ + d 1 • w₂) := by abel
              _ = 0 := sub_eq_zero.mpr hv
          have h0 := hlin2 _ _ hsub
          ext i; fin_cases i <;> exact sub_eq_zero.mp (by tauto)
        · have hsp : ∀ v ∈ W₂, ∃ c : Fin 2 → ZMod 2, c 0 • u₂ + c 1 • w₂ = v := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro z (rfl | rfl)
              · exact ⟨![1, 0], by simp⟩
              · exact ⟨![0, 1], by simp⟩
            · exact ⟨0, by simp⟩
            · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
              exact ⟨c + d, by simp [add_smul]; abel⟩
            · rintro r _ _ ⟨c, rfl⟩
              exact ⟨r • c, by simp [smul_add, mul_smul]⟩
          rcases hsp v hv with ⟨c, hc⟩
          exact ⟨c, Subtype.ext hc⟩
      have hφ₁_bij : Function.Bijective φ₁ := by
        refine ⟨fun c d h => ?_, fun ⟨v, hv⟩ => ?_⟩
        · have hsub : (c 0 - d 0) • u₁ + (c 1 - d 1) • w₁ = 0 := by
            have hv := congr_arg Subtype.val h
            simp only [φ₁, LinearMap.coe_mk, AddHom.coe_mk] at hv
            rw [sub_smul, sub_smul]
            calc c 0 • u₁ - d 0 • u₁ + (c 1 • w₁ - d 1 • w₁)
                = (c 0 • u₁ + c 1 • w₁) - (d 0 • u₁ + d 1 • w₁) := by abel
              _ = 0 := sub_eq_zero.mpr hv
          have h0 := hlin1 _ _ hsub
          ext i; fin_cases i <;> exact sub_eq_zero.mp (by tauto)
        · have hsp : ∀ v ∈ W₁, ∃ c : Fin 2 → ZMod 2, c 0 • u₁ + c 1 • w₁ = v := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro z (rfl | rfl)
              · exact ⟨![1, 0], by simp⟩
              · exact ⟨![0, 1], by simp⟩
            · exact ⟨0, by simp⟩
            · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
              exact ⟨c + d, by simp [add_smul]; abel⟩
            · rintro r _ _ ⟨c, rfl⟩
              exact ⟨r • c, by simp [smul_add, mul_smul]⟩
          rcases hsp v hv with ⟨c, hc⟩
          exact ⟨c, Subtype.ext hc⟩
      let eW : W₂ ≃ₗ[ZMod 2] W₁ :=
        (LinearEquiv.ofBijective φ₂ hφ₂_bij).symm.trans (LinearEquiv.ofBijective φ₁ hφ₁_bij)
      have heW_u : (eW ⟨u₂, Submodule.subset_span (Set.mem_insert u₂ _)⟩).1 = u₁ := by
        have h1 : (LinearEquiv.ofBijective φ₂ hφ₂_bij) ![1, 0] =
            ⟨u₂, Submodule.subset_span (Set.mem_insert u₂ _)⟩ := by
          apply Subtype.ext; simp [φ₂]
        rw [← h1]
        simp [eW, φ₁]
      have heW_w : (eW ⟨w₂, Submodule.subset_span (Set.mem_insert_of_mem u₂ rfl)⟩).1 = w₁ := by
        have h1 : (LinearEquiv.ofBijective φ₂ hφ₂_bij) ![0, 1] =
            ⟨w₂, Submodule.subset_span (Set.mem_insert_of_mem u₂ rfl)⟩ := by
          apply Subtype.ext; simp [φ₂]
        rw [← h1]
        simp [eW, φ₁]
      rcases exists_linearEquiv_extending eW with ⟨E, hE⟩
      let M_mat : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
        ⟨LinearMap.toMatrix' E.toLinearMap, LinearMap.toMatrix' E.symm.toLinearMap, by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id], by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id]⟩
      let sh : Fin m → Bool := boolToZMod2Vec.symm (E (boolToZMod2Vec a₂)) + a₁
      let α : Equiv.Perm (Fin m → Bool) := glToAffinePerm M_mat sh
      have hα_apply : ∀ x : Fin m → Bool,
          α x = boolToZMod2Vec.symm (E (boolToZMod2Vec (x + a₂))) + a₁ := by
        intro x; apply boolToZMod2Vec.injective
        simp only [α, glToAffinePerm_apply, M_mat, sh, map_add,
          AddEquiv.apply_symm_apply, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
        abel
      have hα0 : α a₂ = a₁ := by simp [hα_apply, Cslib.BitString.add_self]
      have hα1 : α (P₂ a₂) = P₁ a₁ := by
        rw [hα_apply (P₂ a₂), show boolToZMod2Vec (P₂ a₂ + a₂) = u₂ from rfl,
          hE ⟨u₂, Submodule.subset_span (Set.mem_insert u₂ _)⟩, heW_u]
        simp [u₁, Cslib.BitString.add_cancel_right]
      have hα2 : α (P₂ (P₂ a₂)) = P₁ (P₁ a₁) := by
        rw [hα_apply (P₂ (P₂ a₂)), show boolToZMod2Vec (P₂ (P₂ a₂) + a₂) = w₂ from rfl,
          hE ⟨w₂, Submodule.subset_span (Set.mem_insert_of_mem u₂ rfl)⟩, heW_w]
        simp [w₁, Cslib.BitString.add_cancel_right]
      refine (affineConjugate_iff _ _).mpr ⟨α, glToAffinePerm_mem M_mat sh, Equiv.ext fun y => ?_⟩
      suffices hinter : ∀ x, P₁ (α x) = α (P₂ x) by simpa [Equiv.Perm.inv_def] using hinter (α⁻¹ y)
      intro x
      by_cases hx0 : x = a₂
      · subst hx0; rw [hα0, hα1]
      · by_cases hx1 : x = P₂ a₂
        · subst hx1; rw [hα1, hα2]
        · by_cases hx2 : x = P₂ (P₂ a₂)
          · subst hx2; rw [hα2, hPPPa₁, hPPPa₂, hα0]
          · have hnot2 : x ∉ permSupport P₂ := by rw [hS₂]; simp [hx0, hx1, hx2]
            have hP2x : P₂ x = x := by by_contra h; exact hnot2 (mem_permSupport_iff.mpr h)
            have hnot1 : α x ∉ permSupport P₁ := by
              rw [hS₁]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hx0 (α.injective (h.trans hα0.symm)),
                fun h => hx1 (α.injective (h.trans hα1.symm)),
                fun h => hx2 (α.injective (h.trans hα2.symm))⟩
            have hP1x : P₁ (α x) = α x := by by_contra h; exact hnot1 (mem_permSupport_iff.mpr h)
            rw [hP1x, hP2x]
    · -- `k = 4, m = 4` with `T ≠ 1`: both `P₁` and `P₂` are translations on affine 2-planes!
      -- Step 1: `U.card = 8`, `permSupport P₁` is disjoint from `(permSupport P₂).image R⁻¹`,
      -- and `Fix(T) = Uᶜ` has size 8!
      have hU_eq8 : U.card = 8 := by omega
      have hdisj : Disjoint (permSupport P₁) ((permSupport P₂).image (fun y => R⁻¹ y)) := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        have hinc := Finset.card_union_add_card_inter
          (permSupport P₁) ((permSupport P₂).image (fun y => R⁻¹ y))
        rw [hk₁, Finset.card_image_of_injective _ R⁻¹.injective, hk₂] at hinc
        change U.card + (permSupport P₁ ∩ (permSupport P₂).image (fun y => R⁻¹ y)).card = 4 + 4
          at hinc
        omega
      have hFix_eq8 : (Finset.univ.filter (fun x : Fin 4 → Bool => T x = x)).card = 8 := by
        have h1 := Finset.card_le_card hfix_sub
        norm_num at hfix_le hUc_card hUc_le
        omega
      -- Step 2: `T x = x + u` for all `x ∉ Fix(T)` for a single nonzero `u`!
      have hT_trans : ∃ u : Fin 4 → Bool, u ≠ 0 ∧ ∀ x, T x ≠ x → T x = x + u := by
        rcases (mem_affinePermSubgroup_iff_exists_gl T).mp hT with ⟨M, b, hMb⟩
        let D : Matrix (Fin 4) (Fin 4) (ZMod 2) := (M : Matrix _ _ (ZMod 2)) - 1
        have hFix_ne : (Finset.univ.filter (fun x : Fin 4 → Bool => T x = x)).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hFix_ne with ⟨z₀, hz₀⟩
        have hz₀_fix : T z₀ = z₀ := (Finset.mem_filter.mp hz₀).2
        have hT_D : ∀ x, boolToZMod2Vec (T x + x) = D *ᵥ boolToZMod2Vec (x + z₀) := by
          intro x
          have h1 := hMb x
          have h2 : (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z₀ + boolToZMod2Vec b =
              boolToZMod2Vec z₀ := by rw [← hMb, hz₀_fix]
          have hbb : boolToZMod2Vec b + boolToZMod2Vec b = 0 := by
            rw [← map_add, Cslib.BitString.add_self, map_zero]
          have hxx : ∀ v : Fin 4 → ZMod 2, v + v = 0 := fun v => by
            ext i; exact zmod2_add_self_ce (v i)
          have hneg : ∀ v : Fin 4 → ZMod 2, -v = v := fun v =>
            (add_eq_zero_iff_eq_neg.mp (hxx v)).symm
          dsimp only [D]
          rw [map_add, h1, map_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
            sub_eq_add_neg, hneg]
          calc (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x + boolToZMod2Vec b +
                boolToZMod2Vec x
              = (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x + boolToZMod2Vec b +
                boolToZMod2Vec x +
                (((M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z₀ + boolToZMod2Vec b) +
                  boolToZMod2Vec z₀) := by rw [h2, hxx, add_zero]
            _ = (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x +
                (M : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z₀ +
                (boolToZMod2Vec x + boolToZMod2Vec z₀) +
                (boolToZMod2Vec b + boolToZMod2Vec b) := by abel
            _ = _ := by rw [hbb, add_zero]
        have hker_card : Nat.card (LinearMap.ker D.mulVecLin) = 8 := by
          let f : { x : Fin 4 → Bool // x ∈ Finset.univ.filter (fun x => T x = x) } →
              LinearMap.ker D.mulVecLin := fun x =>
            ⟨boolToZMod2Vec (x.1 + z₀), by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hT_D,
                (Finset.mem_filter.mp x.2).2, Cslib.BitString.add_self, map_zero]⟩
          have hbij : Function.Bijective f := by
            refine ⟨fun x₁ x₂ h => ?_, fun ⟨v, hv⟩ => ?_⟩
            · have hv := boolToZMod2Vec.injective (congr_arg Subtype.val h)
              apply Subtype.ext
              have := congr_arg (· + z₀) hv; simpa [Cslib.BitString.add_cancel_right] using this
            · let x := boolToZMod2Vec.symm v + z₀
              have hTx : T x = x := by
                have h0 : boolToZMod2Vec (T x + x) = 0 := by
                  rw [hT_D]
                  simpa [x, Cslib.BitString.add_cancel_right] using LinearMap.mem_ker.mp hv
                have h0' := boolToZMod2Vec.injective (h0.trans (map_zero _).symm)
                have := congr_arg (· + x) h0'
                simpa [Cslib.BitString.add_cancel_right] using this
              refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTx⟩⟩, Subtype.ext ?_⟩
              simp [f, x, Cslib.BitString.add_cancel_right]
          rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
            Fintype.card_coe, hFix_eq8]
        have hrank1 : Module.finrank (ZMod 2) (LinearMap.range D.mulVecLin) = 1 := by
          have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker D.mulVecLin) = 3 := by
            have hc := natCard_submodule_eq_pow_finrank (LinearMap.ker D.mulVecLin)
            rw [hker_card] at hc
            have h23 : (2 : ℕ) ^ 3 = 8 := by norm_num
            rw [← h23] at hc
            exact (Nat.pow_right_injective (by omega : 2 ≤ 2) hc).symm
          have hnull := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
          have h4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
          omega
        have hne_bot : LinearMap.range D.mulVecLin ≠ ⊥ := by
          intro hb; rw [hb, finrank_bot] at hrank1; omega
        rcases (Submodule.ne_bot_iff _).mp hne_bot with ⟨uZ, huZ_mem, huZ_ne⟩
        refine ⟨boolToZMod2Vec.symm uZ, fun h0 => huZ_ne (by
          have := congr_arg boolToZMod2Vec h0; simpa using this), fun x hTx => ?_⟩
        have hval_mem : boolToZMod2Vec (T x + x) ∈ LinearMap.range D.mulVecLin := by
          rw [hT_D]; exact LinearMap.mem_range.mpr ⟨boolToZMod2Vec (x + z₀), rfl⟩
        have hval_ne0 : boolToZMod2Vec (T x + x) ≠ 0 := by
          intro h0; apply hTx
          have h1 := boolToZMod2Vec.injective (h0.trans (map_zero _).symm)
          have := congr_arg (· + x) h1; simpa [Cslib.BitString.add_cancel_right] using this
        have hsp_eq : Submodule.span (ZMod 2) {uZ} = LinearMap.range D.mulVecLin :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huZ_mem))
            (by rw [finrank_span_singleton huZ_ne, hrank1])
        have hmem_sp : boolToZMod2Vec (T x + x) ∈ Submodule.span (ZMod 2) {uZ} :=
          hsp_eq ▸ hval_mem
        rcases Submodule.mem_span_singleton.mp hmem_sp with ⟨c, hc⟩
        have heq_uZ : boolToZMod2Vec (T x + x) = uZ := by
          rcases zmod2_cases_ce c with rfl | rfl
          · exfalso; exact hval_ne0 (by simpa using hc.symm)
          · simpa using hc.symm
        have hsum : T x + x = boolToZMod2Vec.symm uZ := by
          rw [← heq_uZ, AddEquiv.symm_apply_apply]
        have := congr_arg (· + x) hsum
        simpa [Cslib.BitString.add_cancel_right, add_comm] using this
      -- Step 3: On `permSupport P₁`, `P₁ x = T x = x + u₁`!
      rcases hT_trans with ⟨u₁, hu₁_ne, hT_u₁⟩
      have hP1_trans : ∀ x ∈ permSupport P₁, P₁ x = x + u₁ := by
        intro x hx
        have hnot2 : x ∉ (permSupport P₂).image (fun y => R⁻¹ y) :=
          Finset.disjoint_left.mp hdisj hx
        have hP2 : P₂ (R x) = R x := by
          by_contra hne
          exact hnot2 (Finset.mem_image.mpr ⟨R x, mem_permSupport_iff.mpr hne,
            by simp [Equiv.Perm.inv_def]⟩)
        have hP1T : P₁ x = T x := by
          have h := congr_arg (fun σ : Equiv.Perm (Fin 4 → Bool) => σ x) hEq
          change P₁ x = L (P₂ (R x)) at h
          rw [hP2] at h; exact h
        rw [hP1T]
        exact hT_u₁ x (hP1T ▸ mem_permSupport_iff.mp hx)
      -- Symmetrically, `P₂ = L⁻¹ * P₁ * R⁻¹` gives `P₂ y = y + u₂` on `permSupport P₂`!
      have hP2_trans : ∃ u₂ : Fin 4 → Bool, u₂ ≠ 0 ∧ ∀ y ∈ permSupport P₂, P₂ y = y + u₂ := by
        let T' : Equiv.Perm (Fin 4 → Bool) := L⁻¹ * R⁻¹
        -- Check directly that `P₂ y = T' y` on `permSupport P₂`.
        have hT'_mem : T' ∈ affinePermSubgroup 4 :=
          (affinePermSubgroup 4).mul_mem ((affinePermSubgroup 4).inv_mem hL)
            ((affinePermSubgroup 4).inv_mem hR)
        have hP2_eq : P₂ = L⁻¹ * P₁ * R⁻¹ := by rw [hEq]; group
        have hT'_ne1 : T' ≠ 1 := by
          intro h1
          have hL' : L⁻¹ = R := eq_inv_of_mul_eq_one_left h1 ▸ inv_inv R
          apply hT1; change L * R = 1; rw [← hL', mul_inv_cancel]
        have hFix'_eq8 : (Finset.univ.filter (fun y : Fin 4 → Bool => T' y = y)).card = 8 := by
          let U' : Finset (Fin 4 → Bool) := permSupport P₂ ∪ (permSupport P₁).image R
          have hsub' : U'ᶜ ⊆ Finset.univ.filter (fun y => T' y = y) := by
            intro y hy
            rw [Finset.mem_compl, Finset.mem_union, not_or] at hy
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ y, ?_⟩
            have hP2 : P₂ y = y := by by_contra h; exact hy.1 (mem_permSupport_iff.mpr h)
            have hP1 : P₁ (R⁻¹ y) = R⁻¹ y := by
              by_contra h
              exact hy.2 (Finset.mem_image.mpr ⟨R⁻¹ y, mem_permSupport_iff.mpr h,
                by simp [Equiv.Perm.inv_def]⟩)
            have hstep := congr_arg (fun σ : Equiv.Perm (Fin 4 → Bool) => σ y) hP2_eq
            change P₂ y = L⁻¹ (P₁ (R⁻¹ y)) at hstep
            rw [hP2, hP1] at hstep; exact hstep.symm
          have hU'le : U'.card ≤ 8 := by
            calc U'.card ≤ (permSupport P₂).card + ((permSupport P₁).image R).card :=
                  Finset.card_union_le _ _
              _ = 8 := by rw [hk₂, Finset.card_image_of_injective _ R.injective, hk₁]
          have h1 := card_fixedPoints_affine_le hT'_mem hT'_ne1
          have h2 : U'ᶜ.card = 16 - U'.card := by rw [Finset.card_compl, Fintype.card_pi]; simp
          have h3 := Finset.card_le_card hsub'
          omega
        -- Same rank-1 argument on `T'`!
        rcases (mem_affinePermSubgroup_iff_exists_gl T').mp hT'_mem with ⟨M', b', hMb'⟩
        let D' : Matrix (Fin 4) (Fin 4) (ZMod 2) := (M' : Matrix _ _ (ZMod 2)) - 1
        rcases Finset.card_pos.mp (by omega :
            0 < (Finset.univ.filter (fun y : Fin 4 → Bool => T' y = y)).card) with ⟨z₀, hz₀⟩
        have hz₀_fix : T' z₀ = z₀ := (Finset.mem_filter.mp hz₀).2
        have hT'_D : ∀ y, boolToZMod2Vec (T' y + y) = D' *ᵥ boolToZMod2Vec (y + z₀) := by
          intro y
          have h1 := hMb' y
          have h2 : (M' : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z₀ + boolToZMod2Vec b' =
              boolToZMod2Vec z₀ := by rw [← hMb', hz₀_fix]
          have hbb : boolToZMod2Vec b' + boolToZMod2Vec b' = 0 := by
            rw [← map_add, Cslib.BitString.add_self, map_zero]
          have hxx : ∀ v : Fin 4 → ZMod 2, v + v = 0 := fun v => by
            ext i; exact zmod2_add_self_ce (v i)
          have hneg : ∀ v : Fin 4 → ZMod 2, -v = v := fun v =>
            (add_eq_zero_iff_eq_neg.mp (hxx v)).symm
          dsimp only [D']
          rw [map_add, h1, map_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
            sub_eq_add_neg, hneg]
          calc (M' : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec y + boolToZMod2Vec b' +
                boolToZMod2Vec y
              = (M' : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec y + boolToZMod2Vec b' +
                boolToZMod2Vec y +
                (((M' : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z₀ + boolToZMod2Vec b') +
                  boolToZMod2Vec z₀) := by rw [h2, hxx, add_zero]
            _ = (M' : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec y +
                (M' : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec z₀ +
                (boolToZMod2Vec y + boolToZMod2Vec z₀) +
                (boolToZMod2Vec b' + boolToZMod2Vec b') := by abel
            _ = _ := by rw [hbb, add_zero]
        have hker_card : Nat.card (LinearMap.ker D'.mulVecLin) = 8 := by
          let f : { y : Fin 4 → Bool // y ∈ Finset.univ.filter (fun y => T' y = y) } →
              LinearMap.ker D'.mulVecLin := fun y =>
            ⟨boolToZMod2Vec (y.1 + z₀), by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hT'_D,
                (Finset.mem_filter.mp y.2).2, Cslib.BitString.add_self, map_zero]⟩
          have hbij : Function.Bijective f := by
            refine ⟨fun y₁ y₂ h => ?_, fun ⟨v, hv⟩ => ?_⟩
            · have hv := boolToZMod2Vec.injective (congr_arg Subtype.val h)
              apply Subtype.ext
              have := congr_arg (· + z₀) hv; simpa [Cslib.BitString.add_cancel_right] using this
            · let y := boolToZMod2Vec.symm v + z₀
              have hTy : T' y = y := by
                have h0 : boolToZMod2Vec (T' y + y) = 0 := by
                  rw [hT'_D]
                  simpa [y, Cslib.BitString.add_cancel_right] using LinearMap.mem_ker.mp hv
                have h0' := boolToZMod2Vec.injective (h0.trans (map_zero _).symm)
                have := congr_arg (· + y) h0'
                simpa [Cslib.BitString.add_cancel_right] using this
              refine ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTy⟩⟩, Subtype.ext ?_⟩
              simp [f, y, Cslib.BitString.add_cancel_right]
          rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
            Fintype.card_coe, hFix'_eq8]
        have hrank1 : Module.finrank (ZMod 2) (LinearMap.range D'.mulVecLin) = 1 := by
          have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker D'.mulVecLin) = 3 := by
            have hc := natCard_submodule_eq_pow_finrank (LinearMap.ker D'.mulVecLin)
            rw [hker_card] at hc
            have h23 : (2 : ℕ) ^ 3 = 8 := by norm_num
            rw [← h23] at hc
            exact (Nat.pow_right_injective (by omega : 2 ≤ 2) hc).symm
          have hnull := LinearMap.finrank_range_add_finrank_ker D'.mulVecLin
          have h4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
          omega
        have hne_bot : LinearMap.range D'.mulVecLin ≠ ⊥ := by
          intro hb; rw [hb, finrank_bot] at hrank1; omega
        rcases (Submodule.ne_bot_iff _).mp hne_bot with ⟨uZ, huZ_mem, huZ_ne⟩
        refine ⟨boolToZMod2Vec.symm uZ, fun h0 => huZ_ne (by
          have := congr_arg boolToZMod2Vec h0; simpa using this), fun y hy => ?_⟩
        have hnot1 : R⁻¹ y ∉ permSupport P₁ := by
          intro h1
          have h2 : R⁻¹ y ∈ (permSupport P₂).image (fun z => R⁻¹ z) :=
            Finset.mem_image.mpr ⟨y, hy, rfl⟩
          exact Finset.disjoint_left.mp hdisj h1 h2
        have hP1 : P₁ (R⁻¹ y) = R⁻¹ y := by by_contra h; exact hnot1 (mem_permSupport_iff.mpr h)
        have hP2T' : P₂ y = T' y := by
          have h := congr_arg (fun σ : Equiv.Perm (Fin 4 → Bool) => σ y) hP2_eq
          change P₂ y = L⁻¹ (P₁ (R⁻¹ y)) at h
          rw [hP1] at h; exact h
        rw [hP2T']
        have hval_mem : boolToZMod2Vec (T' y + y) ∈ LinearMap.range D'.mulVecLin := by
          rw [hT'_D]; exact LinearMap.mem_range.mpr ⟨boolToZMod2Vec (y + z₀), rfl⟩
        have hval_ne0 : boolToZMod2Vec (T' y + y) ≠ 0 := by
          intro h0; apply (mem_permSupport_iff.mp hy)
          rw [hP2T']
          have h1 := boolToZMod2Vec.injective (h0.trans (map_zero _).symm)
          have := congr_arg (· + y) h1; simpa [Cslib.BitString.add_cancel_right] using this
        have hsp_eq : Submodule.span (ZMod 2) {uZ} = LinearMap.range D'.mulVecLin :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huZ_mem))
            (by rw [finrank_span_singleton huZ_ne, hrank1])
        have hmem_sp : boolToZMod2Vec (T' y + y) ∈ Submodule.span (ZMod 2) {uZ} :=
          hsp_eq ▸ hval_mem
        rcases Submodule.mem_span_singleton.mp hmem_sp with ⟨c, hc⟩
        have heq_uZ : boolToZMod2Vec (T' y + y) = uZ := by
          rcases zmod2_cases_ce c with rfl | rfl
          · exfalso; exact hval_ne0 (by simpa using hc.symm)
          · simpa using hc.symm
        have hsum : T' y + y = boolToZMod2Vec.symm uZ := by
          rw [← heq_uZ, AddEquiv.symm_apply_apply]
        have := congr_arg (· + y) hsum
        simpa [Cslib.BitString.add_cancel_right, add_comm] using this
      -- Step 4: Both `P₁` and `P₂` are `(2,2)`-translations on affine 2-planes → affine-conjugate!
      rcases hP2_trans with ⟨u₂, hu₂_ne, hP2_u₂⟩
      have hplane : ∀ (P : Equiv.Perm (Fin 4 → Bool)) (u : Fin 4 → Bool),
          (permSupport P).card = 4 → u ≠ 0 → (∀ x ∈ permSupport P, P x = x + u) →
          ∃ a b : Fin 4 → Bool, b ≠ a ∧ b ≠ a + u ∧
            permSupport P = {a, a + u, b, b + u} := by
        intro P u hcard hu hPu
        rcases Finset.card_pos.mp (by omega : 0 < (permSupport P).card) with ⟨a, ha⟩
        have hau_ne : a + u ≠ a := fun h => hu (by
          have := congr_arg (a + ·) h; simpa [Cslib.BitString.add_cancel_left] using this)
        have hau_mem : a + u ∈ permSupport P := by
          rw [← hPu a ha, mem_permSupport_iff]
          exact fun h => (mem_permSupport_iff.mp ha) (P.injective h)
        have hsub2 : ({a, a + u} : Finset _) ⊆ permSupport P := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exacts [ha, hau_mem]
        have hsdiff : (permSupport P \ {a, a + u}).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, hcard,
            Finset.card_pair hau_ne.symm]
          omega
        rcases hsdiff with ⟨b, hb⟩
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        have hbu_mem : b + u ∈ permSupport P := by
          rw [← hPu b hb.1, mem_permSupport_iff]
          exact fun h => (mem_permSupport_iff.mp hb.1) (P.injective h)
        have hbu_ne_b : b + u ≠ b := fun h => hu (by
          have := congr_arg (b + ·) h; simpa [Cslib.BitString.add_cancel_left] using this)
        have hbu_ne_a : b + u ≠ a := fun h => hb.2.2 (by
          have := congr_arg (· + u) h; simpa [Cslib.BitString.add_cancel_right] using this)
        have hbu_ne_au : b + u ≠ a + u := fun h => hb.2.1 (by
          have := congr_arg (· + u) h; simpa [Cslib.BitString.add_cancel_right] using this)
        have hsub4 : ({a, a + u, b, b + u} : Finset _) ⊆ permSupport P := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl; exacts [ha, hau_mem, hb.1, hbu_mem]
        have hcard4 : ({a, a + u, b, b + u} : Finset _).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hbu_ne_b.symm]
          · simp [Ne.symm hb.2.2, hbu_ne_au.symm]
          · simp [hau_ne.symm, Ne.symm hb.2.1, hbu_ne_a.symm]
        exact ⟨a, b, hb.2.1, hb.2.2, (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm⟩
      rcases hplane P₁ u₁ hk₁ hu₁_ne hP1_trans with ⟨a₁, b₁, hba₁, hbau₁, hS₁⟩
      rcases hplane P₂ u₂ hk₂ hu₂_ne hP2_u₂ with ⟨a₂, b₂, hba₂, hbau₂, hS₂⟩
      -- Map `u₂ ↦ u₁`, `b₂ + a₂ ↦ b₁ + a₁` linearly and shift `a₂ ↦ a₁`
      let v₂ := boolToZMod2Vec u₂
      let w₂ := boolToZMod2Vec (b₂ + a₂)
      let v₁ := boolToZMod2Vec u₁
      let w₁ := boolToZMod2Vec (b₁ + a₁)
      have hlin2 : ∀ c₁ c₂ : ZMod 2, c₁ • v₂ + c₂ • w₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
        intro c₁ c₂ h
        rcases zmod2_cases_ce c₁ with rfl | rfl <;> rcases zmod2_cases_ce c₂ with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp only [zero_smul, one_smul, zero_add] at h
          exfalso; apply hba₂
          have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
          have := congr_arg (· + a₂) h0; simpa [Cslib.BitString.add_cancel_right] using this
        · simp only [zero_smul, one_smul, add_zero] at h
          exact absurd (boolToZMod2Vec.injective (h.trans (map_zero _).symm)) hu₂_ne
        · simp only [one_smul] at h
          exfalso; apply hbau₂
          have h0 := boolToZMod2Vec.injective ((map_add boolToZMod2Vec _ _).trans
            (h.trans (map_zero _).symm))
          have := congr_arg (· + (a₂ + u₂)) h0
          have hrew : u₂ + (b₂ + a₂) + (a₂ + u₂) = b₂ := by
            calc u₂ + (b₂ + a₂) + (a₂ + u₂) = b₂ + (u₂ + u₂) + (a₂ + a₂) := by abel
              _ = b₂ := by simp [Cslib.BitString.add_self]
          rw [hrew, zero_add] at this; exact this
      have hlin1 : ∀ c₁ c₂ : ZMod 2, c₁ • v₁ + c₂ • w₁ = 0 → c₁ = 0 ∧ c₂ = 0 := by
        intro c₁ c₂ h
        rcases zmod2_cases_ce c₁ with rfl | rfl <;> rcases zmod2_cases_ce c₂ with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · simp only [zero_smul, one_smul, zero_add] at h
          exfalso; apply hba₁
          have h0 := boolToZMod2Vec.injective (h.trans (map_zero _).symm)
          have := congr_arg (· + a₁) h0; simpa [Cslib.BitString.add_cancel_right] using this
        · simp only [zero_smul, one_smul, add_zero] at h
          exact absurd (boolToZMod2Vec.injective (h.trans (map_zero _).symm)) hu₁_ne
        · simp only [one_smul] at h
          exfalso; apply hbau₁
          have h0 := boolToZMod2Vec.injective ((map_add boolToZMod2Vec _ _).trans
            (h.trans (map_zero _).symm))
          have := congr_arg (· + (a₁ + u₁)) h0
          have hrew : u₁ + (b₁ + a₁) + (a₁ + u₁) = b₁ := by
            calc u₁ + (b₁ + a₁) + (a₁ + u₁) = b₁ + (u₁ + u₁) + (a₁ + a₁) := by abel
              _ = b₁ := by simp [Cslib.BitString.add_self]
          rw [hrew, zero_add] at this; exact this
      let W₂ := Submodule.span (ZMod 2) ({v₂, w₂} : Set (Fin 4 → ZMod 2))
      let W₁ := Submodule.span (ZMod 2) ({v₁, w₁} : Set (Fin 4 → ZMod 2))
      let φ₂ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] W₂ :=
        { toFun := fun c => ⟨c 0 • v₂ + c 1 • w₂, W₂.add_mem
            (W₂.smul_mem _ (Submodule.subset_span (Set.mem_insert v₂ _)))
            (W₂.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem v₂ rfl)))⟩
          map_add' := fun c d => Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun r c => Subtype.ext (by simp [smul_add, mul_smul]) }
      let φ₁ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] W₁ :=
        { toFun := fun c => ⟨c 0 • v₁ + c 1 • w₁, W₁.add_mem
            (W₁.smul_mem _ (Submodule.subset_span (Set.mem_insert v₁ _)))
            (W₁.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem v₁ rfl)))⟩
          map_add' := fun c d => Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun r c => Subtype.ext (by simp [smul_add, mul_smul]) }
      have hφ₂_bij : Function.Bijective φ₂ := by
        refine ⟨fun c d h => ?_, fun ⟨z, hz⟩ => ?_⟩
        · have hsub : (c 0 - d 0) • v₂ + (c 1 - d 1) • w₂ = 0 := by
            have hv := congr_arg Subtype.val h
            simp only [φ₂, LinearMap.coe_mk, AddHom.coe_mk] at hv
            rw [sub_smul, sub_smul]
            calc c 0 • v₂ - d 0 • v₂ + (c 1 • w₂ - d 1 • w₂)
                = (c 0 • v₂ + c 1 • w₂) - (d 0 • v₂ + d 1 • w₂) := by abel
              _ = 0 := sub_eq_zero.mpr hv
          have h0 := hlin2 _ _ hsub
          ext i; fin_cases i <;> exact sub_eq_zero.mp (by tauto)
        · have hsp : ∀ z ∈ W₂, ∃ c : Fin 2 → ZMod 2, c 0 • v₂ + c 1 • w₂ = z := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro z (rfl | rfl)
              · exact ⟨![1, 0], by simp⟩
              · exact ⟨![0, 1], by simp⟩
            · exact ⟨0, by simp⟩
            · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, by simp [add_smul]; abel⟩
            · rintro r _ _ ⟨c, rfl⟩; exact ⟨r • c, by simp [smul_add, mul_smul]⟩
          rcases hsp z hz with ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
      have hφ₁_bij : Function.Bijective φ₁ := by
        refine ⟨fun c d h => ?_, fun ⟨z, hz⟩ => ?_⟩
        · have hsub : (c 0 - d 0) • v₁ + (c 1 - d 1) • w₁ = 0 := by
            have hv := congr_arg Subtype.val h
            simp only [φ₁, LinearMap.coe_mk, AddHom.coe_mk] at hv
            rw [sub_smul, sub_smul]
            calc c 0 • v₁ - d 0 • v₁ + (c 1 • w₁ - d 1 • w₁)
                = (c 0 • v₁ + c 1 • w₁) - (d 0 • v₁ + d 1 • w₁) := by abel
              _ = 0 := sub_eq_zero.mpr hv
          have h0 := hlin1 _ _ hsub
          ext i; fin_cases i <;> exact sub_eq_zero.mp (by tauto)
        · have hsp : ∀ z ∈ W₁, ∃ c : Fin 2 → ZMod 2, c 0 • v₁ + c 1 • w₁ = z := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro z (rfl | rfl)
              · exact ⟨![1, 0], by simp⟩
              · exact ⟨![0, 1], by simp⟩
            · exact ⟨0, by simp⟩
            · rintro _ _ _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, by simp [add_smul]; abel⟩
            · rintro r _ _ ⟨c, rfl⟩; exact ⟨r • c, by simp [smul_add, mul_smul]⟩
          rcases hsp z hz with ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
      let eW : W₂ ≃ₗ[ZMod 2] W₁ :=
        (LinearEquiv.ofBijective φ₂ hφ₂_bij).symm.trans (LinearEquiv.ofBijective φ₁ hφ₁_bij)
      have heW_v : (eW ⟨v₂, Submodule.subset_span (Set.mem_insert v₂ _)⟩).1 = v₁ := by
        have h1 : (LinearEquiv.ofBijective φ₂ hφ₂_bij) ![1, 0] =
            ⟨v₂, Submodule.subset_span (Set.mem_insert v₂ _)⟩ := by apply Subtype.ext; simp [φ₂]
        rw [← h1]; simp [eW, φ₁]
      have heW_w : (eW ⟨w₂, Submodule.subset_span (Set.mem_insert_of_mem v₂ rfl)⟩).1 = w₁ := by
        have h1 : (LinearEquiv.ofBijective φ₂ hφ₂_bij) ![0, 1] =
            ⟨w₂, Submodule.subset_span (Set.mem_insert_of_mem v₂ rfl)⟩ := by
          apply Subtype.ext; simp [φ₂]
        rw [← h1]; simp [eW, φ₁]
      rcases exists_linearEquiv_extending eW with ⟨E, hE⟩
      let M_mat : Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) :=
        ⟨LinearMap.toMatrix' E.toLinearMap, LinearMap.toMatrix' E.symm.toLinearMap, by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id], by
          rw [← LinearMap.toMatrix'_comp]
          have hc : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by ext v; simp
          rw [hc, LinearMap.toMatrix'_id]⟩
      let sh : Fin 4 → Bool := boolToZMod2Vec.symm (E (boolToZMod2Vec a₂)) + a₁
      let α : Equiv.Perm (Fin 4 → Bool) := glToAffinePerm M_mat sh
      have hα_apply : ∀ x : Fin 4 → Bool,
          α x = boolToZMod2Vec.symm (E (boolToZMod2Vec (x + a₂))) + a₁ := by
        intro x; apply boolToZMod2Vec.injective
        simp only [α, glToAffinePerm_apply, M_mat, sh, map_add,
          AddEquiv.apply_symm_apply, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
        abel
      have hα_add_u : ∀ x : Fin 4 → Bool, α (x + u₂) = α x + u₁ := by
        intro x
        apply boolToZMod2Vec.injective
        simp only [hα_apply, map_add, AddEquiv.apply_symm_apply]
        have hv : E (boolToZMod2Vec u₂) = v₁ := by
          change E v₂ = v₁
          rw [hE ⟨v₂, Submodule.subset_span (Set.mem_insert v₂ _)⟩, heW_v]
        rw [hv]
        simp only [v₁]; abel
      have hαa : α a₂ = a₁ := by simp [hα_apply, Cslib.BitString.add_self]
      have hαau : α (a₂ + u₂) = a₁ + u₁ := by rw [hα_add_u, hαa]
      have hαb : α b₂ = b₁ := by
        rw [hα_apply b₂, show boolToZMod2Vec (b₂ + a₂) = w₂ from rfl,
          hE ⟨w₂, Submodule.subset_span (Set.mem_insert_of_mem v₂ rfl)⟩, heW_w]
        simp [w₁, Cslib.BitString.add_cancel_right]
      have hαbu : α (b₂ + u₂) = b₁ + u₁ := by rw [hα_add_u, hαb]
      refine (affineConjugate_iff _ _).mpr ⟨α, glToAffinePerm_mem M_mat sh, Equiv.ext fun y => ?_⟩
      suffices hinter : ∀ x, P₁ (α x) = α (P₂ x) by simpa [Equiv.Perm.inv_def] using hinter (α⁻¹ y)
      intro x
      by_cases hx : x ∈ permSupport P₂
      · have hαx : α x ∈ permSupport P₁ := by
          rw [hS₂, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hx
          rw [hS₁]
          rcases hx with rfl | rfl | rfl | rfl <;> simp [hαa, hαau, hαb, hαbu]
        rw [hP1_trans (α x) hαx, hP2_u₂ x hx, hα_add_u]
      · have hP2x : P₂ x = x := by by_contra h; exact hx (mem_permSupport_iff.mpr h)
        have hnot1 : α x ∉ permSupport P₁ := by
          intro h1
          rw [hS₁, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at h1
          apply hx; rw [hS₂]
          rcases h1 with h | h | h | h
          · rw [← hαa] at h; rw [α.injective h]; simp
          · rw [← hαau] at h; rw [α.injective h]; simp
          · rw [← hαb] at h; rw [α.injective h]; simp
          · rw [← hαbu] at h; rw [α.injective h]; simp
        have hP1x : P₁ (α x) = α x := by by_contra h; exact hnot1 (mem_permSupport_iff.mpr h)
        rw [hP1x, hP2x]

/-- Setoid of affine-conjugacy classes on length-$k$ cycle structures on $m$ qubits. -/
def affineConjugateSetoid (m k : ℕ) :
    Setoid { P : Equiv.Perm (Fin m → Bool) // (permSupport P).card = k } where
  r P Q := AffineConjugate P.1 Q.1
  iseqv := ⟨fun P => (affineConjugate_equivalence m).refl P.1,
    fun h => (affineConjugate_equivalence m).symm h,
    fun h₁ h₂ => (affineConjugate_equivalence m).trans h₁ h₂⟩

/-- Setoid of two-sided affine-equivalence classes on length-$k$ cycle structures on $m$ qubits. -/
def affineEquivSetoid (m k : ℕ) :
    Setoid { P : Equiv.Perm (Fin m → Bool) // (permSupport P).card = k } where
  r P Q := AffineEquiv P.1 Q.1
  iseqv := ⟨fun P => (affineEquiv_equivalence m).refl P.1,
    fun h => (affineEquiv_equivalence m).symm h,
    fun h₁ h₂ => (affineEquiv_equivalence m).trans h₁ h₂⟩

/-- Adding a control wire induces a bijection between affine-conjugacy classes of length-$k$ cycle
structures on $m$ and $m + 1$ qubits whenever $k \le m + 1$. -/
theorem equiv_affineConjugateClasses_succ {m k : ℕ} (hmk : k ≤ m + 1) :
    Nonempty (Quotient (affineConjugateSetoid m k) ≃
      Quotient (affineConjugateSetoid (m + 1) k)) := by
  let f : Quotient (affineConjugateSetoid m k) → Quotient (affineConjugateSetoid (m + 1) k) :=
    Quotient.lift
      (fun P => Quotient.mk _ ⟨controlledPerm P.1, (card_permSupport_controlledPerm P.1).trans P.2⟩)
      (fun P Q hPQ => Quotient.sound ((affineConjugate_controlledPerm_iff P.1 Q.1).mpr hPQ))
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun P Q h => ?_) hxy
      exact Quotient.sound ((affineConjugate_controlledPerm_iff P.1 Q.1).mp (Quotient.exact h))
    · intro y
      refine Quotient.inductionOn y (fun P => ?_)
      rcases exists_affineConjugate_controlledPerm_of_card_support_le P.1 P.2 hmk with
        ⟨Q, hconj, hQcard⟩
      refine ⟨Quotient.mk _ ⟨Q, hQcard⟩, ?_⟩
      exact Quotient.sound ((affineConjugate_equivalence (m + 1)).symm hconj)
  exact ⟨Equiv.ofBijective f hbij⟩

/-- **Lemma `lem:CS3` (main.tex:481)** (and constancy part of **Theorem `kcycles`**, L425):
The number of affine-equivalence classes of length-$k$ cycle structures on $m$ qubits is constant
for all $m \ge k$ (i.e. $m > k - 1$), and coincides with the number of affine-conjugacy classes
on $k$ qubits. -/
theorem card_affineEquivClasses_const {m k : ℕ} (hmk : k ≤ m) :
    Nat.card (Quotient (affineEquivSetoid m k)) = Nat.card (Quotient (affineEquivSetoid k k)) := by
  have heq_conj : ∀ r : ℕ, k ≤ r →
      Nat.card (Quotient (affineEquivSetoid r k)) =
        Nat.card (Quotient (affineConjugateSetoid r k)) := by
    intro r hkr
    let f : Quotient (affineEquivSetoid r k) → Quotient (affineConjugateSetoid r k) :=
      Quotient.lift (fun P => Quotient.mk _ P) (fun P Q hPQ =>
        Quotient.sound ((affineEquiv_iff_affineConjugate_of_card_support_le P.2 Q.2 hkr).mp hPQ))
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy => Quotient.inductionOn₂ x y (fun P Q h =>
        Quotient.sound (affineConjugate_imp_affineEquiv (Quotient.exact h))) hxy,
        fun y => Quotient.inductionOn y (fun P => ⟨Quotient.mk _ P, rfl⟩)⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  rw [heq_conj m hmk, heq_conj k le_rfl]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases equiv_affineConjugateClasses_succ (m := k + d) (k := k) (by omega) with ⟨e⟩
    rw [← Nat.add_assoc, ← Nat.card_congr e, ih (by omega)]

end Papers.arxiv_2507_14370

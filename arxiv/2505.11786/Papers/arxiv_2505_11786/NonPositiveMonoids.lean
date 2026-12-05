module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Le, "Minkowski-Weyl theorem and
   Gordan's lemma up to symmetry", arXiv:2505.11786 (v1),
   https://arxiv.org/abs/2505.11786v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11786.NonPointedCones

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Classification of Non-Positive Symmetric Normal Monoids

This module characterizes positivity of integer monoids via the lineality space of their conic
hulls (`l:positive-pointed`), and classifies all non-positive `Sym`-invariant normal monoids in
`ℕ →₀ ℤ` (`c:non-positve-monoids`) and non-positive `Sym(n)`-invariant normal monoids in
`Fin n → ℤ` for `n ≥ 2` (`c:non-positive-local-monoids`).

## Main declarations

- `lineal_hull_int_eq_span_units_local`, `lineal_hull_int_eq_span_units`,
  `local_subsingleton_addUnits_iff_salient_hull`, `subsingleton_addUnits_iff_salient_hull`:
  lineality space and positivity characterization for integer monoids.
- `nonnegMonoidLocal`, `nonposMonoidLocal`, `localN1`–`localN5`, `localN2Sub`,
  `nonPositive_localSymInvariant_normal_monoid_iff`: local non-positive normal monoids (`n ≥ 2`).
- `nonnegMonoidGlobal`, `nonposMonoidGlobal`, `globalM1`–`globalM4`, `globalM2Sub`,
  `nonPositive_symInvariant_normal_monoid_iff`,
  `isSymMonoidEquivFG_of_nonPositive_symInvariant_normal`: global non-positive normal monoids.

## Source correspondence

Corresponds to Section 5.2 (`l:positive-pointed`, `c:non-positve-monoids`,
`c:non-positive-local-monoids`) of
`Minkowski-Weyl-and-Gordan_arXiv.tex` (`arXiv:2505.11786v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_11786

open scoped BigOperators Pointwise Matrix

/-! ### Private helper lemmas for integer monoids -/

section Helpers

private lemma coordSumInt_single (i : ℕ) (a : ℤ) : coordSumInt (Finsupp.single i a) = a :=
  Int.cast_injective (α := ℝ) (by rw [intCast_coordSumInt, intFinsuppHom_single, coordSum_single])
private lemma coordSumInt_symActInt (σ : Equiv.Perm.finitary ℕ) (u : ℕ →₀ ℤ) :
    coordSumInt (symActInt σ u) = coordSumInt u := Int.cast_injective (α := ℝ) (by
  rw [intCast_coordSumInt, intFinsuppHom_symActInt, coordSum_symAct, ← intCast_coordSumInt])
private lemma localCoordSumInt_single {n : ℕ} (i : Fin n) (a : ℤ) :
    localCoordSumInt n (Pi.single i a) = a := by classical rw [localCoordSumInt_apply]; simp
private lemma localCoordSumInt_localSymActInt {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℤ) :
    localCoordSumInt n (localSymActInt n σ u) = localCoordSumInt n u := by
  simp only [localCoordSumInt_apply, localSymActInt_apply]; exact Equiv.sum_comp σ.symm u
private lemma intCast_localCoordSumInt {n : ℕ} (u : Fin n → ℤ) :
    (localCoordSumInt n u : ℝ) = localCoordSum n (Pi.intCastAddMonoidHom (Fin n) u) := by
  simp [localCoordSumInt_apply, localCoordSum_apply]

private lemma isLocalSymInt_of_cs {n : ℕ} (P : ℤ → Prop) {S : Set (Fin n → ℤ)}
    (h : ∀ u, u ∈ S ↔ P (localCoordSumInt n u)) : IsLocalSymInvariantInt S := by
  rw [isLocalSymInvariantInt_def]; intro σ u hu
  rw [h, localCoordSumInt_localSymActInt]; exact (h u).mp hu
private lemma isSymInt_of_cs (P : ℤ → Prop) {S : Set (ℕ →₀ ℤ)}
    (h : ∀ u, u ∈ S ↔ P (coordSumInt u)) : IsSymInvariantInt S := by
  rw [isSymInvariantInt_def]; intro σ u hu; rw [h, coordSumInt_symActInt]; exact (h u).mp hu

private lemma latticePoints_eq_of_cast_iff {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    [Module ℝ V] (i : G →+ V) {C : PointedCone ℝ V} {M : AddSubmonoid G}
    (h : ∀ u : G, i u ∈ C ↔ u ∈ M) : C.latticePoints i = M :=
  SetLike.ext fun u ↦ PointedCone.mem_latticePoints.trans (h u)
private lemma nsmulSaturated_latticePoints {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    [Module ℝ V] (C : PointedCone ℝ V) (i : G →+ V) : (C.latticePoints i).NSMulSaturated :=
  fun k u hku ↦ if hk : k = 0 then Or.inl hk
    else Or.inr ((C.nsmul_mem_latticePoints_iff i (Nat.pos_of_ne_zero hk) u).mp hku)
private lemma not_subsingleton_addUnits_of_unit {G : Type*} [AddCommGroup G]
    {N : AddSubmonoid G} {u : G} (hu : u ∈ N) (hnu : -u ∈ N) (hunz : u ≠ 0) :
    ¬ Subsingleton (AddUnits N) := fun hsub ↦ hunz <| congrArg (fun z : AddUnits N ↦ (z : N).1)
  (@Subsingleton.elim _ hsub ⟨⟨u, hu⟩, ⟨-u, hnu⟩, Subtype.ext (add_neg_cancel u),
    Subtype.ext (neg_add_cancel u)⟩ 0)

private def nonnegHalfspaceMonoid {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) : AddSubmonoid G where
  carrier := {u | 0 ≤ φ u}; zero_mem' := by simp
  add_mem' hx hy := by change 0 ≤ φ _; rw [map_add]; exact add_nonneg hx hy
private def nonposHalfspaceMonoid {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) : AddSubmonoid G :=
  nonnegHalfspaceMonoid (-φ)

private lemma monoid_nonneg_ker_eq_sup {G : Type*} [AddCommGroup G]
    (φ : G →+ ℤ) (P K : AddSubmonoid G) (hK : K = (AddMonoidHom.ker φ).toAddSubmonoid)
    (e : G) (heP : e ∈ P) (hφe : φ e = 1) (hP_nn : ∀ u ∈ P, 0 ≤ φ u) :
    nonnegHalfspaceMonoid φ = P ⊔ K := by
  subst hK; refine le_antisymm (fun u hu ↦ ?_) (sup_le hP_nn fun u hu ↦ ?_)
  · change 0 ≤ φ u at hu; rw [AddSubmonoid.mem_sup]; lift φ u to ℕ using hu with k hk
    refine ⟨k • e, P.nsmul_mem heP k, u - k • e, ?_, add_sub_cancel _ _⟩
    rw [AddSubgroup.mem_toAddSubmonoid, AddMonoidHom.mem_ker]; simp [hφe, ← hk]
  · rw [AddSubgroup.mem_toAddSubmonoid, AddMonoidHom.mem_ker] at hu; change 0 ≤ φ u; rw [hu]
private lemma monoid_nonpos_ker_eq_sup {G : Type*} [AddCommGroup G]
    (φ : G →+ ℤ) (P K : AddSubmonoid G) (hK : K = (AddMonoidHom.ker φ).toAddSubmonoid)
    (e : G) (heP : e ∈ P) (hφe : φ e = -1) (hP_np : ∀ u ∈ P, φ u ≤ 0) :
    nonposHalfspaceMonoid φ = P ⊔ K :=
  monoid_nonneg_ker_eq_sup (-φ) P K (by rw [hK]; ext; simp) e heP (by simp [hφe])
    (fun u hu ↦ by simp [hP_np u hu])

private lemma symOrbitInt_union (A B : Set (ℕ →₀ ℤ)) :
    AddSubmonoid.closure (symOrbitInt (A ∪ B)) =
      AddSubmonoid.closure (symOrbitInt A) ⊔ AddSubmonoid.closure (symOrbitInt B) := by
  rw [show symOrbitInt (A ∪ B) = symOrbitInt A ∪ symOrbitInt B by
    ext y; simp only [mem_symOrbitInt_iff, Set.mem_union]; aesop, AddSubmonoid.closure_union]

end Helpers

/-! ### Lineality space of the conic hull of an integer monoid (`l:positive-pointed`) -/

section PositivePointed

private lemma hull_lineal_finset_witness {G V : Type*} [AddCommGroup G] [AddCommGroup V]
    [Module ℝ V] (f : G →+ V) (M : AddSubmonoid G) {x : V}
    (hx : x ∈ (PointedCone.hull ℝ (f '' (M : Set G))).lineal) :
    ∃ F : Finset G, (F : Set G) ⊆ M ∧ x ∈ (PointedCone.hull ℝ (f '' (F : Set G))).lineal := by
  classical rw [PointedCone.mem_lineal, PointedCone.mem_hull_set, PointedCone.mem_hull_set] at hx
  rcases hx with ⟨⟨c₁, hc₁s, hc₁n, hc₁⟩, ⟨c₂, hc₂s, hc₂n, hc₂⟩⟩
  choose g₁ hg₁M hg₁v using fun v (hv : v ∈ c₁.support) ↦ (hc₁s hv : ∃ g ∈ M, f g = v)
  choose g₂ hg₂M hg₂v using fun v (hv : v ∈ c₂.support) ↦ (hc₂s hv : ∃ g ∈ M, f g = v)
  let s₁ : Set G := Set.range fun v : c₁.support ↦ g₁ v.1 v.2
  let s₂ : Set G := Set.range fun v : c₂.support ↦ g₂ v.1 v.2
  have hs : (s₁ ∪ s₂).Finite := (Set.finite_range _).union (Set.finite_range _)
  refine ⟨hs.toFinset, fun z hz ↦ ?_, PointedCone.mem_lineal.mpr ⟨?_, ?_⟩⟩
  · rcases hs.mem_toFinset.mp (Finset.mem_coe.mp hz) with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact hg₁M v.1 v.2
    · exact hg₂M v.1 v.2
  · rw [← hc₁, Finsupp.sum]; exact Submodule.sum_mem _ fun v hv ↦ PointedCone.smul_mem _
      (hc₁n v) (PointedCone.subset_hull ⟨g₁ v hv, Finset.mem_coe.mpr
        (hs.mem_toFinset.mpr (Or.inl ⟨⟨v, hv⟩, rfl⟩)), hg₁v v hv⟩)
  · rw [← hc₂, Finsupp.sum]; exact Submodule.sum_mem _ fun v hv ↦ PointedCone.smul_mem _
      (hc₂n v) (PointedCone.subset_hull ⟨g₂ v hv, Finset.mem_coe.mpr
        (hs.mem_toFinset.mpr (Or.inr ⟨⟨v, hv⟩, rfl⟩)), hg₂v v hv⟩)

private lemma clear_rat_den {n : ℕ} (q : Fin n → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : Fin n → ℤ, ∀ j, (z j : ℝ) = (D : ℝ) * (q j : ℝ) := by
  let D : ℕ := ∏ k : Fin n, (q k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (q k).den_pos
  refine ⟨D, hD_pos, fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ), fun j ↦ ?_⟩
  have hmulN : (q j).den * (D / (q j).den) = D :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hmulQ : ((q j).den : ℚ) * ((D / (q j).den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmulN
  have hq : (((q j).num * ((D / (q j).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q j := by
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num,
      mul_assoc, hmulQ, mul_comm]
  have hr := congrArg (Rat.cast : ℚ → ℝ) hq
  simpa [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using hr

private lemma rat_ker_le_span_int {k n : ℕ} (H : Matrix (Fin k) (Fin n) ℚ) :
    LinearMap.ker (H.map (algebraMap ℚ ℝ)).mulVecLin ≤ Submodule.span ℝ
      {y : Fin n → ℝ | ∃ z : Fin n → ℤ,
        Pi.intCastAddMonoidHom (Fin n) z = y ∧ H.map (algebraMap ℚ ℝ) *ᵥ y = 0} := by
  classical set K_Q := LinearMap.ker H.mulVecLin
  set K_R := LinearMap.ker (H.map (algebraMap ℚ ℝ)).mulVecLin; set d := Module.finrank ℚ K_Q
  have hfinrank_eq : Module.finrank ℝ K_R = d := by
    have hq := H.mulVecLin.finrank_range_add_finrank_ker
    have hr := (H.map (algebraMap ℚ ℝ)).mulVecLin.finrank_range_add_finrank_ker
    simp only [Module.finrank_fintype_fun_eq_card] at hq hr
    have hrank := Matrix.rank_map H (algebraMap ℚ ℝ)
    change H.rank + d = Fintype.card (Fin n) at hq
    change (H.map (algebraMap ℚ ℝ)).rank + Module.finrank ℝ K_R = Fintype.card (Fin n) at hr
    omega
  intro x hx; rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rw [Submodule.finrank_eq_zero.mp (hfinrank_eq.trans hd0), Submodule.mem_bot] at hx
    rw [hx]; exact Submodule.zero_mem _
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    obtain ⟨b⟩ : Nonempty (Module.Basis (Fin d) ℚ K_Q) := ⟨Module.finBasis ℚ K_Q⟩
    let v_R : Fin d → (Fin n → ℝ) := fun r j ↦ ((b r).1 j : ℝ)
    have hv_mem : ∀ r : Fin d, v_R r ∈ K_R := fun r ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply, v_R]
      have hq : ∑ col : Fin n, H row col * (b r).1 col = 0 :=
        congr_fun (LinearMap.mem_ker.mp (b r).2) row
      have hcast := congrArg (algebraMap ℚ ℝ) hq
      simpa only [map_sum, map_mul, map_zero, eq_ratCast] using hcast
    have hv_li : LinearIndependent ℝ v_R := by
      let B_Q : Matrix (Fin d) (Fin n) ℚ := Matrix.of fun r col ↦ (b r).1 col
      have hBQ_li : LinearIndependent ℚ B_Q.row := by
        rw [Fintype.linearIndependent_iff]; intro g hg r
        have hsum : ∑ i : Fin d, g i • (b i).1 = 0 := by
          ext col; simpa [B_Q, Finset.sum_apply] using congr_fun hg col
        have hsumK' : ∑ i : Fin d, g i • b i = 0 := by
          rw [← Subtype.coe_inj]; simp [hsum]
        exact Fintype.linearIndependent_iff.mp b.linearIndependent g hsumK' r
      have hBR := (Matrix.linearIndependent_map_algebraMap_row_iff (R := ℚ) (S := ℝ)).mpr hBQ_li
      rwa [show (B_Q.map (algebraMap ℚ ℝ)).row = v_R from by ext r col; simp [B_Q, v_R]] at hBR
    have hv'_span : Submodule.span ℝ (Set.range (fun r ↦ (⟨v_R r, hv_mem r⟩ : K_R))) = ⊤ :=
      (LinearIndependent.of_comp K_R.subtype hv_li).span_eq_top_of_card_eq_finrank
        (by simp [hfinrank_eq])
    have hx_vR : x ∈ Submodule.span ℝ (Set.range v_R) := by
      have hmap : Submodule.map K_R.subtype (Submodule.span ℝ
          (Set.range (fun r ↦ (⟨v_R r, hv_mem r⟩ : K_R)))) = Submodule.span ℝ (Set.range v_R) :=
        by rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap]; exact ⟨⟨x, hx⟩, by rw [hv'_span]; trivial, rfl⟩
    refine Submodule.span_le.mpr ?_ hx_vR; rintro _ ⟨r, rfl⟩
    obtain ⟨D, hD_pos, z, hz⟩ := clear_rat_den (b r).1
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hiz : Pi.intCastAddMonoidHom (Fin n) z = (D : ℝ) • v_R r := by
      ext j; rw [Pi.intCastAddMonoidHom_apply, Pi.smul_apply, smul_eq_mul]; exact hz j
    let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∃ z : Fin n → ℤ,
      Pi.intCastAddMonoidHom (Fin n) z = y ∧ H.map (algebraMap ℚ ℝ) *ᵥ y = 0}
    have hmem : Pi.intCastAddMonoidHom (Fin n) z ∈ Submodule.span ℝ S :=
      Submodule.subset_span ⟨z, rfl, by
        have hker : H.map (algebraMap ℚ ℝ) *ᵥ v_R r = 0 := by
          simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp (hv_mem r)
        rw [hiz, Matrix.mulVec_smul, hker, smul_zero]⟩
    have hsm : (D : ℝ)⁻¹ • Pi.intCastAddMonoidHom (Fin n) z ∈ Submodule.span ℝ S :=
      Submodule.smul_mem _ _ hmem
    rwa [hiz, inv_smul_smul₀ hD_ne] at hsm

/-- Local version of `l:positive-pointed` on `Fin n → ℤ`: the lineality space of the conic hull
of `M_n : AddSubmonoid (Fin n → ℤ)` is spanned by the additive units of `M_n`. -/
theorem lineal_hull_int_eq_span_units_local {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ)) :
    let i : (Fin n → ℤ) →+ (Fin n → ℝ) := Pi.intCastAddMonoidHom (Fin n)
    (PointedCone.hull ℝ (i '' (M_n : Set (Fin n → ℤ)))).lineal =
      Submodule.span ℝ (i '' {u : Fin n → ℤ | u ∈ M_n ∧ -u ∈ M_n}) := by
  classical dsimp only; let i : (Fin n → ℤ) →+ (Fin n → ℝ) := Pi.intCastAddMonoidHom (Fin n)
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨G, hG_sub, hx_lin⟩ := hull_lineal_finset_witness i M_n hx
    let C : PointedCone ℝ (Fin n → ℝ) := PointedCone.hull ℝ (i '' (G : Set (Fin n → ℤ)))
    let castQ : (Fin n → ℤ) → (Fin n → ℚ) := fun g j ↦ (g j : ℚ)
    obtain ⟨k, H, _, hH_real⟩ := exists_rat_matrix_pointedCone_hull_eq (G.image castQ)
    have himg : (fun g : Fin n → ℚ ↦ fun j ↦ (g j : ℝ)) '' (G.image castQ : Set (Fin n → ℚ)) =
        i '' (G : Set (Fin n → ℤ)) := by
      ext y; simp only [Finset.coe_image, Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, by ext j; simp [i, castQ]⟩,
        by rintro ⟨g, hg, rfl⟩; exact ⟨castQ g, ⟨g, hg, rfl⟩, by ext j; simp [i, castQ]⟩⟩
    have hC_real : (C : Set (Fin n → ℝ)) = {z | H.map (algebraMap ℚ ℝ) *ᵥ z ≤ 0} := by
      rw [show C = PointedCone.hull ℝ ((fun g : Fin n → ℚ ↦ fun j ↦ (g j : ℝ)) ''
        (G.image castQ : Set (Fin n → ℚ))) from congrArg (PointedCone.hull ℝ) himg.symm, hH_real]
      rfl
    have hx_ker : x ∈ LinearMap.ker (H.map (algebraMap ℚ ℝ)).mulVecLin := by
      rw [PointedCone.mem_lineal, ← SetLike.mem_coe, ← SetLike.mem_coe, hC_real] at hx_lin
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact le_antisymm hx_lin.1 (neg_nonpos.mp (by simpa [Matrix.mulVec_neg] using hx_lin.2))
    refine Submodule.span_le.mpr ?_ (rat_ker_le_span_int H hx_ker); rintro _ ⟨z, rfl, hz_ker⟩
    have hC_le : C ≤ PointedCone.hull ℝ (i '' (M_n : Set (Fin n → ℤ))) :=
      Submodule.span_mono (Set.image_mono hG_sub)
    have hsat := nsmulSaturation_eq_latticePoints_local M_n
    have hz_sat : z ∈ M_n.nsmulSaturation := by
      rw [hsat, PointedCone.mem_latticePoints]; refine hC_le ?_
      change i z ∈ (C : Set (Fin n → ℝ)); rw [hC_real]; exact le_of_eq hz_ker
    have hnz_sat : -z ∈ M_n.nsmulSaturation := by
      rw [hsat, PointedCone.mem_latticePoints]; refine hC_le ?_
      change i (-z) ∈ (C : Set (Fin n → ℝ))
      rw [hC_real, Set.mem_ofPred_eq, map_neg, Matrix.mulVec_neg, hz_ker, neg_zero]
    obtain ⟨k₁, hk₁_pos, hk₁⟩ := AddSubmonoid.mem_nsmulSaturation.mp hz_sat
    obtain ⟨k₂, hk₂_pos, hk₂⟩ := AddSubmonoid.mem_nsmulSaturation.mp hnz_sat
    have hm_ne : ((k₁ * k₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hk₁_pos hk₂_pos).ne'
    have hum : (k₁ * k₂) • z ∈ M_n ∧ -((k₁ * k₂) • z) ∈ M_n :=
      ⟨by rw [mul_comm k₁ k₂, mul_nsmul']; exact M_n.nsmul_mem hk₁ k₂,
       by rw [← smul_neg, mul_nsmul']; exact M_n.nsmul_mem hk₂ k₁⟩
    rw [show i z = (((k₁ * k₂ : ℕ) : ℝ)⁻¹) • i ((k₁ * k₂) • z) by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k₁ * k₂) • z, hum, rfl⟩)
  · rintro _ ⟨u, ⟨hu, hnu⟩, rfl⟩; rw [SetLike.mem_coe, PointedCone.mem_lineal]
    exact ⟨PointedCone.subset_hull ⟨u, hu, rfl⟩,
      by rw [← map_neg]; exact PointedCone.subset_hull ⟨-u, hnu, rfl⟩⟩

/-- Lemma (`l:positive-pointed`, lineality equality): for any monoid `M : AddSubmonoid (ℕ →₀ ℤ)`,
the lineality space of `PointedCone.hull ℝ (intFinsuppHom '' M)` is spanned over `ℝ` by the group
of units `{u ∈ M | -u ∈ M}`. -/
theorem lineal_hull_int_eq_span_units (M : AddSubmonoid (ℕ →₀ ℤ)) :
    (PointedCone.hull ℝ (intFinsuppHom '' (M : Set (ℕ →₀ ℤ)))).lineal =
      Submodule.span ℝ (intFinsuppHom '' {u : ℕ →₀ ℤ | u ∈ M ∧ -u ∈ M}) := by
  classical refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨F, hF_sub, hx_lin⟩ := hull_lineal_finset_witness intFinsuppHom M hx
    let N : ℕ := F.sup fun y : ℕ →₀ ℤ ↦ y.support.sup Nat.succ
    let truncInt : (ℕ →₀ ℤ) →+ (Fin N → ℤ) :=
      { toFun := fun y k ↦ y k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have htrunc_emb (y : ℕ →₀ ℤ) (hy : ∀ j, N ≤ j → y j = 0) :
        embedFinInt N (truncInt y) = y := by
      ext j; by_cases hj : j < N
      · rw [embedFinInt_apply_lt _ hj]; rfl
      · rw [embedFinInt_apply_ge _ (not_lt.mp hj), hy j (not_lt.mp hj)]
    let M_N := M.comap (embedFinInt N); let i_N := Pi.intCastAddMonoidHom (Fin N)
    have htrunc_in : ∀ w ∈ PointedCone.hull ℝ (intFinsuppHom '' (F : Set (ℕ →₀ ℤ))),
        embedFinLinear N (truncFinsupp N w) = w ∧
          truncFinsupp N w ∈ PointedCone.hull ℝ (i_N '' (M_N : Set (Fin N → ℤ))) := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨y, hyF, rfl⟩
        have hte := htrunc_emb y (finsupp_vanish_of_sup_le
          (Finset.le_sup (f := fun z : ℕ →₀ ℤ ↦ z.support.sup Nat.succ) hyF))
        have hti : truncFinsupp N (intFinsuppHom y) = i_N (truncInt y) := by
          ext j; rw [truncFinsupp_apply, intFinsuppHom_apply]; rfl
        refine ⟨by rw [hti, ← intFinsuppHom_embedFinInt, hte], hti ▸ PointedCone.subset_hull
          ⟨truncInt y, by change embedFinInt N _ ∈ M; rw [hte]; exact hF_sub hyF, rfl⟩⟩
      | zero => simp
      | add _ _ _ _ ha hb =>
        exact ⟨by rw [map_add, map_add, ha.1, hb.1],
          by rw [map_add]; exact Submodule.add_mem _ ha.2 hb.2⟩
      | smul c a _ ha =>
        have h1 : truncFinsupp N ((c : ℝ) • a) = (c : ℝ) • truncFinsupp N a := map_smul _ _ _
        have h2 : embedFinLinear N ((c : ℝ) • truncFinsupp N a) =
            (c : ℝ) • embedFinLinear N (truncFinsupp N a) := map_smul _ _ _
        refine ⟨by change embedFinLinear N (truncFinsupp N ((c : ℝ) • a)) = (c : ℝ) • a
                   rw [h1, h2, ha.1],
          by change truncFinsupp N ((c : ℝ) • a) ∈ _
             rw [h1]; exact PointedCone.smul_mem _ c.2 ha.2⟩
    have hx1 := htrunc_in x (PointedCone.mem_lineal.mp hx_lin).1
    have hx2 := htrunc_in (-x) (PointedCone.mem_lineal.mp hx_lin).2
    have hxN_lin : truncFinsupp N x ∈
        (PointedCone.hull ℝ (i_N '' (M_N : Set (Fin N → ℤ)))).lineal :=
      PointedCone.mem_lineal.mpr ⟨hx1.2, by simpa [map_neg] using hx2.2⟩
    rw [lineal_hull_int_eq_span_units_local M_N] at hxN_lin
    have hmap_span : Submodule.map (embedFinLinear N)
        (Submodule.span ℝ (i_N '' {u : Fin N → ℤ | u ∈ M_N ∧ -u ∈ M_N})) ≤
        Submodule.span ℝ (intFinsuppHom '' {u : ℕ →₀ ℤ | u ∈ M ∧ -u ∈ M}) := by
      rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨u, ⟨hu, hnu⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨embedFinInt N u, ⟨M.mem_comap.mp hu,
        by rw [← map_neg]; exact M.mem_comap.mp hnu⟩, intFinsuppHom_embedFinInt u⟩
    rw [← hx1.1]; exact hmap_span ⟨truncFinsupp N x, hxN_lin, rfl⟩
  · rintro _ ⟨u, ⟨hu, hnu⟩, rfl⟩; rw [SetLike.mem_coe, PointedCone.mem_lineal]
    exact ⟨PointedCone.subset_hull ⟨u, hu, rfl⟩,
      by rw [← map_neg]; exact PointedCone.subset_hull ⟨-u, hnu, rfl⟩⟩

private lemma subsingleton_addUnits_iff_span_units_eq_bot {G V : Type*} [AddCommGroup G]
    [AddCommGroup V] [Module ℝ V] (f : G →+ V) (hf : Function.Injective f) (M : AddSubmonoid G) :
    Subsingleton (AddUnits M) ↔ Submodule.span ℝ (f '' {u : G | u ∈ M ∧ -u ∈ M}) = ⊥ := by
  rw [AddCommMonoid.subsingleton_addUnits_iff]
  refine ⟨fun hpos ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun hbot x y hxy ↦ ?_⟩
  · refine (Submodule.mem_bot ℝ).mp ((Submodule.span_le.mpr ?_) hx)
    rintro _ ⟨u, ⟨hu, hnu⟩, rfl⟩
    have hu0 : u = 0 := congrArg Subtype.val
      (hpos ⟨u, hu⟩ ⟨-u, hnu⟩ (Subtype.ext (add_neg_cancel u)))
    simp [hu0]
  · have hmem : f (x : G) ∈ Submodule.span ℝ (f '' {u : G | u ∈ M ∧ -u ∈ M}) :=
      Submodule.subset_span ⟨(x : G),
        ⟨x.2, neg_eq_of_add_eq_zero_right (congrArg Subtype.val hxy) ▸ y.2⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact Subtype.ext (hf (hmem.trans (map_zero f).symm))

/-- Local version of `l:positive-pointed` (positivity equivalence):
`M_n : AddSubmonoid (Fin n → ℤ)` is positive iff its conic hull in `Fin n → ℝ` is salient. -/
theorem local_subsingleton_addUnits_iff_salient_hull {n : ℕ} (M_n : AddSubmonoid (Fin n → ℤ)) :
    Subsingleton (AddUnits M_n) ↔
      ((PointedCone.hull ℝ (Pi.intCastAddMonoidHom (Fin n) '' (M_n : Set (Fin n → ℤ))) :
        PointedCone ℝ (Fin n → ℝ)) : ConvexCone ℝ (Fin n → ℝ)).Salient := by
  rw [salient_iff_lineal_eq_bot, lineal_hull_int_eq_span_units_local M_n]
  exact subsingleton_addUnits_iff_span_units_eq_bot _
    (fun _ _ h ↦ funext fun j ↦ Int.cast_injective (congr_fun h j)) M_n

/-- Lemma (`l:positive-pointed`, positivity equivalence): `M : AddSubmonoid (ℕ →₀ ℤ)` is positive
(`Subsingleton (AddUnits M)`) iff `PointedCone.hull ℝ (intFinsuppHom '' M)` is salient. -/
theorem subsingleton_addUnits_iff_salient_hull (M : AddSubmonoid (ℕ →₀ ℤ)) :
    Subsingleton (AddUnits M) ↔ ((PointedCone.hull ℝ (intFinsuppHom '' (M : Set (ℕ →₀ ℤ))) :
        PointedCone ℝ (ℕ →₀ ℝ)) : ConvexCone ℝ (ℕ →₀ ℝ)).Salient := by
  rw [salient_iff_lineal_eq_bot, lineal_hull_int_eq_span_units M]
  exact subsingleton_addUnits_iff_span_units_eq_bot _ intFinsuppHom_injective M

end PositivePointed

/-! ### Local non-positive symmetric normal monoids (`c:non-positive-local-monoids`) -/

section LocalMonoids

/-- The local nonnegative integer orthant monoid `ℤ^n_{≥ 0}` in `Fin n → ℤ`. -/
def nonnegMonoidLocal (n : ℕ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {u | ∀ i : Fin n, 0 ≤ u i}; zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
@[simp] lemma mem_nonnegMonoidLocal_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ nonnegMonoidLocal n ↔ ∀ i : Fin n, 0 ≤ u i := by rfl

/-- The local nonpositive integer orthant monoid `ℤ^n_{≤ 0}` in `Fin n → ℤ`. -/
def nonposMonoidLocal (n : ℕ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {u | ∀ i : Fin n, u i ≤ 0}; zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonpos (hx i) (hy i)
@[simp] lemma mem_nonposMonoidLocal_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ nonposMonoidLocal n ↔ ∀ i : Fin n, u i ≤ 0 := by rfl

/-- The ambient lattice `Fin n → ℤ` as an additive submonoid (`N_1`). -/
def localN1 (n : ℕ) : AddSubmonoid (Fin n → ℤ) := ⊤
lemma localN1_def (n : ℕ) : localN1 n = (⊤ : AddSubmonoid (Fin n → ℤ)) := by rfl
lemma mem_localN1 {n : ℕ} {u : Fin n → ℤ} : u ∈ localN1 n := by rw [localN1_def]; trivial

/-- The kernel subgroup `{u : Fin n → ℤ | localCoordSumInt n u = 0}`. -/
def localN2Sub (n : ℕ) : AddSubgroup (Fin n → ℤ) := AddMonoidHom.ker (localCoordSumInt n)
lemma localN2Sub_def (n : ℕ) : localN2Sub n = AddMonoidHom.ker (localCoordSumInt n) := by rfl
@[simp] lemma mem_localN2Sub_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ localN2Sub n ↔ localCoordSumInt n u = 0 := by rw [localN2Sub_def, AddMonoidHom.mem_ker]

/-- The monoid `N_2 = {u : Fin n → ℤ | localCoordSumInt n u = 0}`. -/
def localN2 (n : ℕ) : AddSubmonoid (Fin n → ℤ) := (localN2Sub n).toAddSubmonoid
lemma localN2_def (n : ℕ) : localN2 n = (localN2Sub n).toAddSubmonoid := by rfl
@[simp] lemma mem_localN2_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ localN2 n ↔ localCoordSumInt n u = 0 := by
  rw [localN2_def, AddSubgroup.mem_toAddSubmonoid, mem_localN2Sub_iff]

/-- The halfspace monoid `N_3 = {u : Fin n → ℤ | 0 ≤ localCoordSumInt n u}`. -/
def localN3 (n : ℕ) : AddSubmonoid (Fin n → ℤ) := nonnegHalfspaceMonoid (localCoordSumInt n)
@[simp] lemma mem_localN3_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ localN3 n ↔ 0 ≤ localCoordSumInt n u := by rfl

/-- The halfspace monoid `N_4 = {u : Fin n → ℤ | localCoordSumInt n u ≤ 0}`. -/
def localN4 (n : ℕ) : AddSubmonoid (Fin n → ℤ) := nonposHalfspaceMonoid (localCoordSumInt n)
@[simp] lemma mem_localN4_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ localN4 n ↔ localCoordSumInt n u ≤ 0 := by
  change 0 ≤ -localCoordSumInt n u ↔ _
  exact neg_nonneg

/-- The diagonal submonoid `N_5 = {(a, ..., a) : Fin n → ℤ | a : ℤ}`. -/
def localN5 (n : ℕ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {u | ∃ a : ℤ, (fun _ : Fin n ↦ a) = u}
  zero_mem' := ⟨0, rfl⟩; add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
lemma mem_localN5_iff {n : ℕ} {u : Fin n → ℤ} :
    u ∈ localN5 n ↔ ∃ a : ℤ, (fun _ : Fin n ↦ a) = u := by rfl

lemma localSymInvariantInt_localN1 (n : ℕ) :
    IsLocalSymInvariantInt (localN1 n : Set (Fin n → ℤ)) :=
  isLocalSymInt_of_cs (fun _ ↦ True) fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_localN1⟩
lemma localSymInvariantInt_localN2 (n : ℕ) :
    IsLocalSymInvariantInt (localN2 n : Set (Fin n → ℤ)) :=
  isLocalSymInt_of_cs (· = 0) fun _ ↦ mem_localN2_iff
lemma localSymInvariantInt_localN3 (n : ℕ) :
    IsLocalSymInvariantInt (localN3 n : Set (Fin n → ℤ)) :=
  isLocalSymInt_of_cs (0 ≤ ·) fun _ ↦ mem_localN3_iff
lemma localSymInvariantInt_localN4 (n : ℕ) :
    IsLocalSymInvariantInt (localN4 n : Set (Fin n → ℤ)) :=
  isLocalSymInt_of_cs (· ≤ 0) fun _ ↦ mem_localN4_iff
lemma localSymInvariantInt_localN5 (n : ℕ) :
    IsLocalSymInvariantInt (localN5 n : Set (Fin n → ℤ)) := by
  rw [isLocalSymInvariantInt_def]; intro _ _ hu; rcases mem_localN5_iff.mp hu with ⟨a, rfl⟩
  exact mem_localN5_iff.mpr ⟨a, funext fun i ↦ by simp [localSymActInt_apply]⟩

lemma localD1_latticePoints_eq (n : ℕ) :
    (localD1 n).latticePoints (Pi.intCastAddMonoidHom (Fin n)) = localN1 n :=
  latticePoints_eq_of_cast_iff _ fun _ ↦ by simp [localD1_def, localN1_def]
lemma localD2_latticePoints_eq (n : ℕ) :
    (localD2 n).latticePoints (Pi.intCastAddMonoidHom (Fin n)) = localN2 n :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [mem_localD2_iff, mem_localN2_iff, ← intCast_localCoordSumInt]; exact_mod_cast Iff.rfl
lemma localD3_latticePoints_eq (n : ℕ) :
    (localD3 n).latticePoints (Pi.intCastAddMonoidHom (Fin n)) = localN3 n :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [mem_localD3_iff, mem_localN3_iff, ← intCast_localCoordSumInt]; exact_mod_cast Iff.rfl
lemma localD4_latticePoints_eq (n : ℕ) :
    (localD4 n).latticePoints (Pi.intCastAddMonoidHom (Fin n)) = localN4 n :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [mem_localD4_iff, mem_localN4_iff, ← intCast_localCoordSumInt]; exact_mod_cast Iff.rfl
lemma localD5_latticePoints_eq (n : ℕ) :
    (localD5 n).latticePoints (Pi.intCastAddMonoidHom (Fin n)) = localN5 n :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [localD5_def, PointedCone.mem_ofSubmodule_iff, mem_localD5Sub_iff_forall_eq]
    rw [mem_localN5_iff]; refine ⟨fun h ↦ ?_, by rintro ⟨a, rfl⟩ i j; simp⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
    · exact ⟨u ⟨0, hn⟩, funext fun i ↦ Int.cast_injective (h ⟨0, hn⟩ i)⟩
lemma nsmulSaturated_localN1 (n : ℕ) : (localN1 n).NSMulSaturated :=
  localD1_latticePoints_eq n ▸ nsmulSaturated_latticePoints (localD1 n) _
lemma nsmulSaturated_localN2 (n : ℕ) : (localN2 n).NSMulSaturated :=
  localD2_latticePoints_eq n ▸ nsmulSaturated_latticePoints (localD2 n) _
lemma nsmulSaturated_localN3 (n : ℕ) : (localN3 n).NSMulSaturated :=
  localD3_latticePoints_eq n ▸ nsmulSaturated_latticePoints (localD3 n) _
lemma nsmulSaturated_localN4 (n : ℕ) : (localN4 n).NSMulSaturated :=
  localD4_latticePoints_eq n ▸ nsmulSaturated_latticePoints (localD4 n) _
lemma nsmulSaturated_localN5 (n : ℕ) : (localN5 n).NSMulSaturated :=
  localD5_latticePoints_eq n ▸ nsmulSaturated_latticePoints (localD5 n) _

/-- Alternative description of `localN2 n` for `n ≥ 2` as `ℤ · Sym(n)(e_0 - e_1)`. -/
theorem localN2_eq_closure_localSymOrbitInt {n : ℕ} (hn : 2 ≤ n) :
    localN2 n = AddSubmonoid.closure (localSymOrbitInt
      ({Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℤ) - Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℤ),
        -(Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℤ) -
          Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℤ))} : Set (Fin n → ℤ))) := by
  classical let e0 : Fin n → ℤ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin n → ℤ := Pi.single ⟨1, by omega⟩ 1; let d01 : Fin n → ℤ := e0 - e1
  let S := AddSubmonoid.closure (localSymOrbitInt ({d01, -d01} : Set (Fin n → ℤ)))
  refine le_antisymm (fun u hu ↦ ?_) (AddSubmonoid.closure_le.mpr fun _ hy ↦ ?_)
  · have hdec : u = localCoordSumInt n u • e0 + ∑ i : Fin n, u i • (Pi.single i 1 - e0) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, localCoordSumInt_apply]
      rw [show (∑ i : Fin n, u i • Pi.single i (1 : ℤ)) = u by
        ext j; simp [Finset.sum_apply, Pi.single_apply], add_sub_cancel]
    rw [hdec, mem_localN2_iff.mp hu, zero_zsmul, zero_add]
    refine S.sum_mem fun i _ ↦ ?_; by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [e0]
    · obtain ⟨σ, hσ0, hσ1⟩ := exists_local_pair_map
        (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]) (Ne.symm hi)
      have heq : localSymActInt n σ (-d01) = Pi.single i (1 : ℤ) - e0 := by
        rw [map_neg, map_sub, localSymActInt_single, localSymActInt_single, hσ0, hσ1, neg_sub]
      rcases le_or_gt 0 (u i) with hui | hui
      · lift u i to ℕ using hui with k; rw [natCast_zsmul]
        exact S.nsmul_mem (AddSubmonoid.subset_closure
          (mem_localSymOrbitInt_iff.mpr ⟨σ, -d01, by simp, heq⟩)) k
      · lift -u i to ℕ using neg_nonneg.mpr hui.le with k hk
        rw [show u i • (Pi.single i (1 : ℤ) - e0) = k • localSymActInt n σ d01 by
          rw [neg_eq_iff_eq_neg.mp hk.symm, neg_zsmul, natCast_zsmul, ← smul_neg, ← heq,
            ← map_neg, neg_neg]]
        exact S.nsmul_mem (AddSubmonoid.subset_closure
          (mem_localSymOrbitInt_iff.mpr ⟨σ, d01, by simp, rfl⟩)) k
  · rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, z, hz, rfl⟩
    rw [SetLike.mem_coe, mem_localN2_iff, localCoordSumInt_localSymActInt]
    rcases hz with rfl | hz; · simp
    · rw [Set.mem_singleton_iff.mp hz]; simp

/-- Alternative description of `localN3 n` for `n ≥ 1` as `nonnegMonoidLocal n ⊔ localN2 n`. -/
theorem localN3_eq_sup {n : ℕ} (hn : 1 ≤ n) : localN3 n = nonnegMonoidLocal n ⊔ localN2 n := by
  classical
  exact monoid_nonneg_ker_eq_sup (localCoordSumInt n) (nonnegMonoidLocal n) (localN2 n)
    (by rw [localN2_def, localN2Sub_def]) (Pi.single ⟨0, hn⟩ 1)
    (mem_nonnegMonoidLocal_iff.mpr fun i ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num)
    (localCoordSumInt_single ⟨0, hn⟩ 1) fun u hu ↦ by
      rw [localCoordSumInt_apply]; exact Finset.sum_nonneg fun i _ ↦ hu i

/-- Alternative description of `localN4 n` for `n ≥ 1` as `nonposMonoidLocal n ⊔ localN2 n`. -/
theorem localN4_eq_sup {n : ℕ} (hn : 1 ≤ n) : localN4 n = nonposMonoidLocal n ⊔ localN2 n := by
  classical
  exact monoid_nonpos_ker_eq_sup (localCoordSumInt n) (nonposMonoidLocal n) (localN2 n)
    (by rw [localN2_def, localN2Sub_def]) (-Pi.single ⟨0, hn⟩ 1)
    (mem_nonposMonoidLocal_iff.mpr fun i ↦ by
      rw [Pi.neg_apply, Pi.single_apply]; split_ifs <;> norm_num)
    (by rw [map_neg, localCoordSumInt_single]) fun u hu ↦ by
      rw [localCoordSumInt_apply]; exact Finset.sum_nonpos fun i _ ↦ hu i

/-- Alternative description of `localN5 n` as `AddSubmonoid.closure {ones, -ones}`. -/
theorem localN5_eq_closure (n : ℕ) : localN5 n = AddSubmonoid.closure
    ({(fun _ : Fin n ↦ (1 : ℤ)), (fun _ : Fin n ↦ (-1 : ℤ))} : Set (Fin n → ℤ)) := by
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr fun _ h ↦ h.elim (fun h ↦ h ▸ ⟨1, rfl⟩)
    (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ ⟨-1, rfl⟩))
  rintro _ ⟨a, rfl⟩; rcases le_or_gt 0 a with ha | ha
  · lift a to ℕ using ha with k
    rw [show (fun _ : Fin n ↦ (k : ℤ)) = k • fun _ : Fin n ↦ (1 : ℤ) from funext fun _ ↦ by simp]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) k
  · lift -a to ℕ using neg_nonneg.mpr ha.le with k hk
    rw [show (fun _ : Fin n ↦ a) = k • (fun _ : Fin n ↦ (-1 : ℤ)) by
      ext i; simp [neg_eq_iff_eq_neg.mp hk.symm]]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) k

/-- For `n ≥ 2`, the five local monoids `localN1 n`, ..., `localN5 n` are pairwise distinct. -/
theorem localMonoids_pairwise_ne {n : ℕ} (hn : 2 ≤ n) :
    List.Pairwise (· ≠ ·) [localN1 n, localN2 n, localN3 n, localN4 n, localN5 n] := by
  classical let e0 : Fin n → ℤ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin n → ℤ := Pi.single ⟨1, by omega⟩ 1
  let onesZ : Fin n → ℤ := fun _ ↦ 1; have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨he0_0, he0_1, he1_0, he1_1⟩ := pair_single_eval (α := ℤ) hn e0 e1 rfl rfl
  have hnot5 : ∀ v : Fin n → ℤ, v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ → v ∉ localN5 n := by
    rintro v hne ⟨a, rfl⟩; exact hne rfl
  refine pairwise_five_of_sep (a := e0) (b := -e0) (d := e0 - e1) (o := onesZ)
    mem_localN1 mem_localN1 (by simp [e0]) (by simp [e0]) (by simp [e0])
    (hnot5 _ (by rw [he0_0, he0_1]; norm_num)) (by simp [e0]) (by simp [e0]) (by simp [e0])
    (by simp [e0, e1])
    (hnot5 _ (by rw [Pi.sub_apply, Pi.sub_apply, he0_0, he0_1, he1_0, he1_1]; norm_num))
    ⟨1, rfl⟩ (by rw [mem_localN4_iff, localCoordSumInt_apply]; simp [onesZ]; omega)

/-- Corollary (`c:non-positive-local-monoids`): for `n ≥ 2`, the non-positive `Sym(n)`-invariant
normal monoids in `Fin n → ℤ` are precisely `localN1 n`, `localN2 n`, `localN3 n`, `localN4 n`,
and `localN5 n`. -/
theorem nonPositive_localSymInvariant_normal_monoid_iff {n : ℕ} (hn : 2 ≤ n)
    {M_n : AddSubmonoid (Fin n → ℤ)} :
    (IsLocalSymInvariantInt (M_n : Set (Fin n → ℤ)) ∧ M_n.NSMulSaturated ∧
      ¬ Subsingleton (AddUnits M_n)) ↔
      M_n = localN1 n ∨ M_n = localN2 n ∨ M_n = localN3 n ∨
        M_n = localN4 n ∨ M_n = localN5 n := by
  classical let i := Pi.intCastAddMonoidHom (Fin n); constructor
  · rintro ⟨hM, hnorm, _⟩
    let C_n := PointedCone.hull ℝ (i '' (M_n : Set (Fin n → ℤ)))
    have hC_ns : ¬ (C_n : ConvexCone ℝ (Fin n → ℝ)).Salient := by
      rwa [← local_subsingleton_addUnits_iff_salient_hull M_n]
    have hC_inv : IsLocalSymInvariant (C_n : Set (Fin n → ℝ)) := by
      rw [isLocalSymInvariant_def]; intro σ _ hx
      exact cone_hull_map_invariant i M_n (localSymAct n σ) (localSymActInt n σ)
        (fun g ↦ (piIntCast_localSymActInt σ g).symm) (fun g hg ↦ hM.localSymActInt_mem σ hg) hx
    have hM_eq_lat : M_n = C_n.latticePoints i := by
      rw [← nsmulSaturation_eq_latticePoints_local M_n]
      exact (AddSubmonoid.nsmulSaturation_eq_self hnorm).symm
    rcases (nonPointed_localSymInvariant_cone_iff hn).mp ⟨hC_inv, hC_ns⟩
      with h1 | h2 | h3 | h4 | h5
    · left; rw [hM_eq_lat, h1, localD1_latticePoints_eq]
    · right; left; rw [hM_eq_lat, h2, localD2_latticePoints_eq]
    · right; right; left; rw [hM_eq_lat, h3, localD3_latticePoints_eq]
    · right; right; right; left; rw [hM_eq_lat, h4, localD4_latticePoints_eq]
    · right; right; right; right; rw [hM_eq_lat, h5, localD5_latticePoints_eq]
  · let d01 : Fin n → ℤ := Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1
    have hd_nz : d01 ≠ 0 := fun h ↦ by
      have := congr_fun h ⟨0, by omega⟩; simp [d01, Fin.ext_iff] at this
    have hones_nz : (fun _ : Fin n ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
      have := congr_fun h ⟨0, by omega⟩; simp at this
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨localSymInvariantInt_localN1 n, nsmulSaturated_localN1 n,
        not_subsingleton_addUnits_of_unit mem_localN1 mem_localN1 hd_nz⟩
    · exact ⟨localSymInvariantInt_localN2 n, nsmulSaturated_localN2 n,
        not_subsingleton_addUnits_of_unit (by simp [d01]) (by simp [d01]) hd_nz⟩
    · exact ⟨localSymInvariantInt_localN3 n, nsmulSaturated_localN3 n,
        not_subsingleton_addUnits_of_unit (by simp [d01]) (by simp [d01]) hd_nz⟩
    · exact ⟨localSymInvariantInt_localN4 n, nsmulSaturated_localN4 n,
        not_subsingleton_addUnits_of_unit (by simp [d01]) (by simp [d01]) hd_nz⟩
    · exact ⟨localSymInvariantInt_localN5 n, nsmulSaturated_localN5 n,
        not_subsingleton_addUnits_of_unit ⟨1, rfl⟩ ⟨-1, rfl⟩ hones_nz⟩

end LocalMonoids

/-! ### Global non-positive symmetric normal monoids (`c:non-positve-monoids`) -/

section GlobalMonoids

/-- The global nonnegative integer orthant monoid `ℤ^{(ℕ)}_{≥ 0}` in `ℕ →₀ ℤ`. -/
def nonnegMonoidGlobal : AddSubmonoid (ℕ →₀ ℤ) where
  carrier := {u | ∀ i : ℕ, 0 ≤ u i}; zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
@[simp] lemma mem_nonnegMonoidGlobal_iff {u : ℕ →₀ ℤ} :
    u ∈ nonnegMonoidGlobal ↔ ∀ i : ℕ, 0 ≤ u i := by rfl

/-- The global nonpositive integer orthant monoid `ℤ^{(ℕ)}_{≤ 0}` in `ℕ →₀ ℤ`. -/
def nonposMonoidGlobal : AddSubmonoid (ℕ →₀ ℤ) where
  carrier := {u | ∀ i : ℕ, u i ≤ 0}; zero_mem' _ := le_rfl
  add_mem' hx hy i := add_nonpos (hx i) (hy i)
@[simp] lemma mem_nonposMonoidGlobal_iff {u : ℕ →₀ ℤ} :
    u ∈ nonposMonoidGlobal ↔ ∀ i : ℕ, u i ≤ 0 := by rfl

/-- The ambient lattice `ℕ →₀ ℤ` as an additive submonoid (`M_1`). -/
noncomputable def globalM1 : AddSubmonoid (ℕ →₀ ℤ) := ⊤
lemma globalM1_def : globalM1 = (⊤ : AddSubmonoid (ℕ →₀ ℤ)) := by rfl
lemma mem_globalM1 {u : ℕ →₀ ℤ} : u ∈ globalM1 := by rw [globalM1_def]; trivial

/-- The kernel subgroup `{u : ℕ →₀ ℤ | coordSumInt u = 0}`. -/
noncomputable def globalM2Sub : AddSubgroup (ℕ →₀ ℤ) := AddMonoidHom.ker coordSumInt
lemma globalM2Sub_def : globalM2Sub = AddMonoidHom.ker coordSumInt := by rfl
@[simp] lemma mem_globalM2Sub_iff {u : ℕ →₀ ℤ} : u ∈ globalM2Sub ↔ coordSumInt u = 0 := by
  rw [globalM2Sub_def, AddMonoidHom.mem_ker]

/-- The monoid `M_2 = {u : ℕ →₀ ℤ | coordSumInt u = 0}`. -/
noncomputable def globalM2 : AddSubmonoid (ℕ →₀ ℤ) := globalM2Sub.toAddSubmonoid
lemma globalM2_def : globalM2 = globalM2Sub.toAddSubmonoid := by rfl
@[simp] lemma mem_globalM2_iff {u : ℕ →₀ ℤ} : u ∈ globalM2 ↔ coordSumInt u = 0 := by
  rw [globalM2_def, AddSubgroup.mem_toAddSubmonoid, mem_globalM2Sub_iff]

/-- The halfspace monoid `M_3 = {u : ℕ →₀ ℤ | 0 ≤ coordSumInt u}`. -/
noncomputable def globalM3 : AddSubmonoid (ℕ →₀ ℤ) := nonnegHalfspaceMonoid coordSumInt
@[simp] lemma mem_globalM3_iff {u : ℕ →₀ ℤ} : u ∈ globalM3 ↔ 0 ≤ coordSumInt u := by rfl

/-- The halfspace monoid `M_4 = {u : ℕ →₀ ℤ | coordSumInt u ≤ 0}`. -/
noncomputable def globalM4 : AddSubmonoid (ℕ →₀ ℤ) := nonposHalfspaceMonoid coordSumInt
@[simp] lemma mem_globalM4_iff {u : ℕ →₀ ℤ} : u ∈ globalM4 ↔ coordSumInt u ≤ 0 := by
  change 0 ≤ -coordSumInt u ↔ _
  exact neg_nonneg

lemma symInvariantInt_globalM1 : IsSymInvariantInt (globalM1 : Set (ℕ →₀ ℤ)) :=
  isSymInt_of_cs (fun _ ↦ True) fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_globalM1⟩
lemma symInvariantInt_globalM2 : IsSymInvariantInt (globalM2 : Set (ℕ →₀ ℤ)) :=
  isSymInt_of_cs (· = 0) fun _ ↦ mem_globalM2_iff
lemma symInvariantInt_globalM3 : IsSymInvariantInt (globalM3 : Set (ℕ →₀ ℤ)) :=
  isSymInt_of_cs (0 ≤ ·) fun _ ↦ mem_globalM3_iff
lemma symInvariantInt_globalM4 : IsSymInvariantInt (globalM4 : Set (ℕ →₀ ℤ)) :=
  isSymInt_of_cs (· ≤ 0) fun _ ↦ mem_globalM4_iff

lemma globalC1_latticePoints_eq : globalC1.latticePoints intFinsuppHom = globalM1 :=
  latticePoints_eq_of_cast_iff _ fun _ ↦ by simp [globalC1_def, globalM1_def]
lemma globalC2_latticePoints_eq : globalC2.latticePoints intFinsuppHom = globalM2 :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [mem_globalC2_iff, mem_globalM2_iff, ← intCast_coordSumInt]; exact_mod_cast Iff.rfl
lemma globalC3_latticePoints_eq : globalC3.latticePoints intFinsuppHom = globalM3 :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [mem_globalC3_iff, mem_globalM3_iff, ← intCast_coordSumInt]; exact_mod_cast Iff.rfl
lemma globalC4_latticePoints_eq : globalC4.latticePoints intFinsuppHom = globalM4 :=
  latticePoints_eq_of_cast_iff _ fun u ↦ by
    rw [mem_globalC4_iff, mem_globalM4_iff, ← intCast_coordSumInt]; exact_mod_cast Iff.rfl
lemma nsmulSaturated_globalM1 : globalM1.NSMulSaturated :=
  globalC1_latticePoints_eq ▸ nsmulSaturated_latticePoints globalC1 intFinsuppHom
lemma nsmulSaturated_globalM2 : globalM2.NSMulSaturated :=
  globalC2_latticePoints_eq ▸ nsmulSaturated_latticePoints globalC2 intFinsuppHom
lemma nsmulSaturated_globalM3 : globalM3.NSMulSaturated :=
  globalC3_latticePoints_eq ▸ nsmulSaturated_latticePoints globalC3 intFinsuppHom
lemma nsmulSaturated_globalM4 : globalM4.NSMulSaturated :=
  globalC4_latticePoints_eq ▸ nsmulSaturated_latticePoints globalC4 intFinsuppHom

/-- Alternative description of `globalM2` as `ℤ · Sym(e_0 - e_1)`. -/
theorem globalM2_eq_closure_symOrbitInt : globalM2 = AddSubmonoid.closure (symOrbitInt
    ({Finsupp.single 0 (1 : ℤ) - Finsupp.single 1 (1 : ℤ),
      -(Finsupp.single 0 (1 : ℤ) - Finsupp.single 1 (1 : ℤ))} : Set (ℕ →₀ ℤ))) := by
  classical let d01 : ℕ →₀ ℤ := Finsupp.single 0 (1 : ℤ) - Finsupp.single 1 (1 : ℤ)
  refine le_antisymm (fun u hu ↦ ?_) (AddSubmonoid.closure_le.mpr fun _ hy ↦ ?_)
  · let N := max 2 (u.support.sup Nat.succ); let u_N : Fin N → ℤ := fun k ↦ u k
    have hu_eq : embedFinInt N u_N = u := by
      ext j; by_cases hj : j < N
      · rw [embedFinInt_apply_lt _ hj]
      · rw [embedFinInt_apply_ge _ (not_lt.mp hj),
          finsupp_vanish_of_sup_le (le_max_right _ _) j (not_lt.mp hj)]
    have huN : u_N ∈ localN2 N := by
      rw [mem_localN2_iff, ← coordSumInt_embedFinInt, hu_eq]; exact mem_globalM2_iff.mp hu
    rw [localN2_eq_closure_localSymOrbitInt (le_max_left _ _)] at huN
    have hmap : AddSubmonoid.map (embedFinInt N) (AddSubmonoid.closure (localSymOrbitInt
        ({Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℤ) - Pi.single (⟨1, by omega⟩ : Fin N) (1 : ℤ),
          -(Pi.single (⟨0, by omega⟩ : Fin N) (1 : ℤ) -
            Pi.single (⟨1, by omega⟩ : Fin N) (1 : ℤ))} : Set (Fin N → ℤ)))) ≤
        AddSubmonoid.closure (symOrbitInt ({d01, -d01} : Set (ℕ →₀ ℤ))) := by
      rw [AddMonoidHom.map_mclosure, AddSubmonoid.closure_le]; rintro _ ⟨_, hy, rfl⟩
      rcases mem_localSymOrbitInt_iff.mp hy with ⟨σ, z, hz, rfl⟩
      rw [← symActInt_embedPerm_embedFinInt]; rcases hz with rfl | hz
      · exact AddSubmonoid.subset_closure (mem_symOrbitInt_iff.mpr
          ⟨embedPerm N σ, d01, by simp, by simp [d01]⟩)
      · rw [Set.mem_singleton_iff.mp hz]
        exact AddSubmonoid.subset_closure (mem_symOrbitInt_iff.mpr
          ⟨embedPerm N σ, -d01, by simp, by simp [d01]⟩)
    rw [← hu_eq]; exact hmap ⟨u_N, huN, rfl⟩
  · rcases mem_symOrbitInt_iff.mp hy with ⟨σ, z, hz, rfl⟩
    rw [SetLike.mem_coe, mem_globalM2_iff, coordSumInt_symActInt]
    rcases hz with rfl | hz
    · simp [coordSumInt_single]
    · rw [Set.mem_singleton_iff.mp hz]; simp [coordSumInt_single]

/-- Alternative description of `globalM3` as `nonnegMonoidGlobal ⊔ globalM2`. -/
theorem globalM3_eq_sup : globalM3 = nonnegMonoidGlobal ⊔ globalM2 :=
  monoid_nonneg_ker_eq_sup coordSumInt nonnegMonoidGlobal globalM2
    (by rw [globalM2_def, globalM2Sub_def]) (Finsupp.single 0 1)
    (mem_nonnegMonoidGlobal_iff.mpr fun i ↦ by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
    (coordSumInt_single 0 1) fun u hu ↦ by
      rw [coordSumInt_apply]; exact Finset.sum_nonneg fun i _ ↦ hu i

/-- Alternative description of `globalM4` as `nonposMonoidGlobal ⊔ globalM2`. -/
theorem globalM4_eq_sup : globalM4 = nonposMonoidGlobal ⊔ globalM2 :=
  monoid_nonpos_ker_eq_sup coordSumInt nonposMonoidGlobal globalM2
    (by rw [globalM2_def, globalM2Sub_def]) (-Finsupp.single 0 1)
    (mem_nonposMonoidGlobal_iff.mpr fun i ↦ by
      rw [Finsupp.neg_apply, Finsupp.single_apply]; split_ifs <;> norm_num)
    (by simp [coordSumInt_single]) fun u hu ↦ by
      rw [coordSumInt_apply]; exact Finset.sum_nonpos fun i _ ↦ hu i

/-- The four monoids `globalM1`, `globalM2`, `globalM3`, `globalM4` are pairwise distinct. -/
theorem globalMonoids_pairwise_ne :
    List.Pairwise (· ≠ ·) [globalM1, globalM2, globalM3, globalM4] :=
  pairwise_four_of_sep (a := Finsupp.single 0 (1 : ℤ)) (b := -Finsupp.single 0 (1 : ℤ))
    mem_globalM1 mem_globalM1 (by simp [coordSumInt_single]) (by simp [coordSumInt_single])
    (by simp [coordSumInt_single]) (by simp [coordSumInt_single]) (by simp [coordSumInt_single])
    (by simp [coordSumInt_single])

/-- Corollary (`c:non-positve-monoids`, classification): the non-positive `Sym`-invariant normal
monoids in `ℕ →₀ ℤ` are precisely `globalM1`, `globalM2`, `globalM3`, and `globalM4`. -/
theorem nonPositive_symInvariant_normal_monoid_iff {M : AddSubmonoid (ℕ →₀ ℤ)} :
    (IsSymInvariantInt (M : Set (ℕ →₀ ℤ)) ∧ M.NSMulSaturated ∧ ¬ Subsingleton (AddUnits M)) ↔
      M = globalM1 ∨ M = globalM2 ∨ M = globalM3 ∨ M = globalM4 := by
  constructor
  · rintro ⟨hM, hnorm, _⟩
    let C : PointedCone ℝ (ℕ →₀ ℝ) := PointedCone.hull ℝ (intFinsuppHom '' (M : Set (ℕ →₀ ℤ)))
    have hC_ns : ¬ (C : ConvexCone ℝ (ℕ →₀ ℝ)).Salient := by
      rwa [← subsingleton_addUnits_iff_salient_hull M]
    have hC_inv : IsSymInvariant (C : Set (ℕ →₀ ℝ)) := by
      rw [isSymInvariant_def]; intro σ _ hx
      exact cone_hull_map_invariant intFinsuppHom M (symAct σ) (symActInt σ)
        (fun g ↦ (intFinsuppHom_symActInt σ g).symm) (fun g hg ↦ hM.symActInt_mem σ hg) hx
    have hM_eq_lat : M = C.latticePoints intFinsuppHom := by
      rw [← nsmulSaturation_eq_latticePoints_global M]
      exact (AddSubmonoid.nsmulSaturation_eq_self hnorm).symm
    rcases nonPointed_symInvariant_cone_iff.mp ⟨hC_inv, hC_ns⟩ with h1 | h2 | h3 | h4
    · left; rw [hM_eq_lat, h1, globalC1_latticePoints_eq]
    · right; left; rw [hM_eq_lat, h2, globalC2_latticePoints_eq]
    · right; right; left; rw [hM_eq_lat, h3, globalC3_latticePoints_eq]
    · right; right; right; rw [hM_eq_lat, h4, globalC4_latticePoints_eq]
  · have hd_nz : Finsupp.single 0 (1 : ℤ) - Finsupp.single 1 (1 : ℤ) ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨symInvariantInt_globalM1, nsmulSaturated_globalM1,
        not_subsingleton_addUnits_of_unit mem_globalM1 mem_globalM1 hd_nz⟩
    · exact ⟨symInvariantInt_globalM2, nsmulSaturated_globalM2, not_subsingleton_addUnits_of_unit
        (by simp [coordSumInt_single]) (by simp [coordSumInt_single]) hd_nz⟩
    · exact ⟨symInvariantInt_globalM3, nsmulSaturated_globalM3, not_subsingleton_addUnits_of_unit
        (by simp [coordSumInt_single]) (by simp [coordSumInt_single]) hd_nz⟩
    · exact ⟨symInvariantInt_globalM4, nsmulSaturated_globalM4, not_subsingleton_addUnits_of_unit
        (by simp [coordSumInt_single]) (by simp [coordSumInt_single]) hd_nz⟩

private lemma closure_symOrbitInt_signed_single_zero_eq (s : ℤ) (hs : s = 1 ∨ s = -1) :
    AddSubmonoid.closure (symOrbitInt ({s • Finsupp.single 0 (1 : ℤ)} : Set (ℕ →₀ ℤ))) =
      if s = 1 then nonnegMonoidGlobal else nonposMonoidGlobal := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ hy ↦ ?_) fun u hu ↦ ?_
  · rcases mem_symOrbitInt_iff.mp hy with ⟨σ, _, rfl, rfl⟩
    rw [map_zsmul, symActInt_single]; rcases hs with rfl | rfl
    · simp only [↓reduceIte, one_zsmul, SetLike.mem_coe, mem_nonnegMonoidGlobal_iff,
        Finsupp.single_apply]
      exact fun _ ↦ by split_ifs <;> norm_num
    · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, SetLike.mem_coe,
        mem_nonposMonoidGlobal_iff, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      exact fun _ ↦ by split_ifs <;> norm_num
  · rw [show u = ∑ i ∈ u.support, u i • Finsupp.single i (1 : ℤ) by
      conv_lhs => rw [← Finsupp.sum_single u, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Finsupp.smul_single]]
    refine AddSubmonoid.sum_mem _ fun i _ ↦ ?_
    let σ : Equiv.Perm.finitary ℕ := ⟨Equiv.swap 0 i, swapPerm_mem_finitary 0 i⟩
    have hmem : s • Finsupp.single i (1 : ℤ) ∈ AddSubmonoid.closure _ :=
      AddSubmonoid.subset_closure (mem_symOrbitInt_iff.mpr
        ⟨σ, s • Finsupp.single 0 1, Set.mem_singleton _,
          by rw [map_zsmul, symActInt_single]; simp [σ]⟩)
    rcases hs with rfl | rfl
    · lift u i to ℕ using (by simpa using (mem_nonnegMonoidGlobal_iff.mp hu) i) with k
      rw [natCast_zsmul]; exact AddSubmonoid.nsmul_mem _ (by simpa using hmem) k
    · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte] at hu
      lift -u i to ℕ using neg_nonneg.mpr ((mem_nonposMonoidGlobal_iff.mp hu) i) with k hk
      rw [show u i • Finsupp.single i (1 : ℤ) = k • ((-1 : ℤ) • Finsupp.single i 1) by
        rw [neg_eq_iff_eq_neg.mp hk.symm, neg_zsmul, natCast_zsmul, ← smul_neg]; simp]
      exact AddSubmonoid.nsmul_mem _ hmem k

/-- Corollary (`c:non-positve-monoids`, finite generation): every non-positive `Sym`-invariant
normal monoid in `ℕ →₀ ℤ` is `Sym`-equivariantly finitely generated. -/
theorem isSymMonoidEquivFG_of_nonPositive_symInvariant_normal {M : AddSubmonoid (ℕ →₀ ℤ)}
    (hM : IsSymInvariantInt (M : Set (ℕ →₀ ℤ))) (hnorm : M.NSMulSaturated)
    (hnp : ¬ Subsingleton (AddUnits M)) : IsSymMonoidEquivFG M := by
  classical let e0 : ℕ →₀ ℤ := Finsupp.single 0 (1 : ℤ)
  let d01 : ℕ →₀ ℤ := e0 - Finsupp.single 1 (1 : ℤ)
  have hpos_eq := closure_symOrbitInt_signed_single_zero_eq 1 (Or.inl rfl)
  simp only [↓reduceIte, one_smul] at hpos_eq
  have hneg_eq := closure_symOrbitInt_signed_single_zero_eq (-1) (Or.inr rfl)
  simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte, neg_one_smul] at hneg_eq
  rw [isSymMonoidEquivFG_def]
  rcases nonPositive_symInvariant_normal_monoid_iff.mp ⟨hM, hnorm, hnp⟩ with rfl | rfl | rfl | rfl
  · refine ⟨{e0, -e0}, le_antisymm (fun x _ ↦ ?_) le_top⟩
    rw [Finset.coe_pair, ← Set.singleton_union, symOrbitInt_union, hpos_eq, hneg_eq,
      show x = x.mapRange (max · 0) (by simp) + x.mapRange (min · 0) (by simp) by ext i; simp]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.mem_sup_left (mem_nonnegMonoidGlobal_iff.mpr fun _
      ↦ by simp)) (AddSubmonoid.mem_sup_right (mem_nonposMonoidGlobal_iff.mpr fun _ ↦ by simp))
  · exact ⟨{d01, -d01}, by rw [Finset.coe_pair]; exact globalM2_eq_closure_symOrbitInt⟩
  · exact ⟨{e0, d01, -d01}, by rw [globalM3_eq_sup, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton, ← Set.singleton_union, symOrbitInt_union, hpos_eq,
      globalM2_eq_closure_symOrbitInt]⟩
  · exact ⟨{-e0, d01, -d01}, by rw [globalM4_eq_sup, Finset.coe_insert, Finset.coe_insert,
      Finset.coe_singleton, ← Set.singleton_union, symOrbitInt_union, hneg_eq,
      globalM2_eq_closure_symOrbitInt]⟩

end GlobalMonoids

end Papers.arxiv_2505_11786

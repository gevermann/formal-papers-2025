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
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.Idempotents

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Face
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Demazure Root Orbits on Affine Toric Varieties

Direct formalization of the toric orbit decomposition and the one-parameter unipotent orbit
geometry of `[AKZ2012, Proposition 2.1, Lemma 2.2]` recalled in Section 8.1 of Nistiuk and
Zaitseva, *Root monoids and active algebraic groups* (`arXiv:2510.16638`), using standard Lean
axioms.
-/

public section

open TauCeti.Toric
open PointedCone (hull subset_hull ofSubmodule)
open ToricRay (faceEmbedding)

namespace Papers.arxiv_2510_16638

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

section ToricOrbitDecomposition

/-- Every $K$-point of an affine toric variety $X_\sigma$ over an integral domain lies in the
torus orbit $O_\beta$ of a unique face $\beta \preceq \sigma$. -/
theorem exists_face_mem_torusOrbit {K : Type*} [CommRing K] [IsDomain K]
    {hi : IsIntegralLattice i} {σ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (x : ToricPoint K hi σ) :
    ∃! β : PointedCone ℝ V, β.IsFaceOf σ ∧ x ∈ torusOrbit K hi σ β := by
  let F : SaturatedAddSubmonoid (dualSemigroup hi σ) :=
    { carrier := {u | x (charMonomial K u) ≠ 0}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simpa [charMonomial_add, map_mul] using mul_ne_zero ha hb
      addSaturated := fun _ _ hab => by
        change x (charMonomial K (_ + _)) ≠ 0 at hab
        rw [charMonomial_add, map_mul] at hab
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩ }
  let β := (dualSemigroupFaceCone hi F).toPointedCone
  have hβ : β.IsFaceOf σ := (dualSemigroupFaceCone hi F).isFaceOf
  have hF : dualSemigroupPerp hi σ β = F.toAddSubmonoid :=
    (toAddSubmonoid_dualSemigroupFace hi hβ.le).symm.trans <|
      congrArg SaturatedAddSubmonoid.toAddSubmonoid
        (IsLatticeRational.dualSemigroupFace_cone hi hσ.rational F)
  exact ⟨β, ⟨hβ, mem_torusOrbit_iff.mpr fun _ => by rw [hF]; rfl⟩, fun β' ⟨hβ', hx'⟩ =>
    (IsLatticeRational.dualSemigroupPerp_eq_iff hi hσ.rational hβ' hβ).mp
      (by ext u; rw [hF]; exact mem_torusOrbit_iff.mp hx' u)⟩

/-- If a point lies in both the orbit closure $\overline{O_\gamma}$ and the torus orbit
$O_\beta$ for faces $\gamma, \beta \preceq \sigma$, then $\gamma \subseteq \beta$. -/
theorem face_le_of_mem_torusOrbitClosure {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ β : PointedCone ℝ V} (hσ : IsToricCone i σ) (hγ : γ.IsFaceOf σ) (hβ : β.IsFaceOf σ)
    {x : ToricPoint K hi σ} (hx_cl : x ∈ torusOrbitClosure K hi σ γ)
    (hx_orb : x ∈ torusOrbit K hi σ β) : γ ≤ β :=
  (IsLatticeRational.le_iff_dualSemigroupPerp_le hi hσ.rational hγ hβ).mpr fun u hu => by_contra
    fun hn =>
      (mem_torusOrbit_iff.mp hx_orb u).mp hu ((mem_torusOrbitClosure_iff hγ.le).mp hx_cl u hn)

private lemma torusOrbit_eq_of_mem {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ β₁ β₂ : PointedCone ℝ V} (hσ : IsToricCone i σ) (hβ₁ : β₁.IsFaceOf σ)
    (hβ₂ : β₂.IsFaceOf σ) {x : ToricPoint K hi σ}
    (hx₁ : x ∈ torusOrbit K hi σ β₁) (hx₂ : x ∈ torusOrbit K hi σ β₂) :
    β₁ = β₂ :=
  (IsLatticeRational.dualSemigroupPerp_eq_iff hi hσ.rational hβ₁ hβ₂).mp
    (by ext u; exact (mem_torusOrbit_iff.mp hx₁ u).trans (mem_torusOrbit_iff.mp hx₂ u).symm)

private lemma torusOrbit_eq_zero_of_notMem {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ γ : PointedCone ℝ V} {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ)
    {u : dualSemigroup hi σ} (hu : u ∉ dualSemigroupPerp hi σ γ) :
    x (charMonomial K u) = 0 :=
  by_contra fun hne => hu ((mem_torusOrbit_iff.mp hx u).mpr hne)

end ToricOrbitDecomposition

section Section81AKZ

variable {hi : IsIntegralLattice i} {σ γ : PointedCone ℝ V}

private lemma demazure_self {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) : e (primitiveGenerator hi hσ ρ) = -1 :=
  ((isDemazureRoot_iff hi hσ ρ e).mp he).1

private lemma memConePerp_apply {e : N →+ ℤ} (hperp : MemConePerp hi γ e) {y : V}
    (hy : y ∈ γ) : hi.realCharacter e y = 0 :=
  (memConePerp_iff hi γ e).mp hperp y hy

private lemma dualSemigroup_eval_nonneg (hσ : IsToricCone i σ) (u : dualSemigroup hi σ)
    (ρ : ToricRay σ) : 0 ≤ u.1 (primitiveGenerator hi hσ ρ) :=
  (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 ρ

private lemma eval_eq_zero_of_mem_perp {u : dualSemigroup hi σ}
    (hu : u ∈ dualSemigroupPerp hi σ γ) {p : N} (hp : i p ∈ γ) : u.1 p = 0 := by
  have h0 := mem_dualSemigroupPerp_iff.mp hu _ hp
  rw [hi.realCharacter_apply] at h0
  exact_mod_cast h0

private lemma demazureShift_notMem_perp {hσ : IsToricCone i σ} {ρ : ToricRay σ} {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (hperp : MemConePerp hi γ e) {u : dualSemigroup hi σ}
    (hu : u ∉ dualSemigroupPerp hi σ γ) {m : ℕ}
    (hm : m ≤ (u.1 (primitiveGenerator hi hσ ρ)).toNat) :
    demazureShift he u m ∉ dualSemigroupPerp hi σ γ :=
  fun hmem => hu <| mem_dualSemigroupPerp_iff.mpr fun y hy => by
    have hu0 := dualSemigroup_eval_nonneg hσ u ρ
    have h0 := mem_dualSemigroupPerp_iff.mp hmem y hy
    rw [demazureShift_coe he u (by omega), map_add, LinearMap.add_apply, map_nsmul,
      LinearMap.smul_apply, memConePerp_apply hperp hy, smul_zero, add_zero] at h0
    exact h0

private lemma poly_eq_zero_of_eval_sdiff {K : Type*} [Field K] [CharZero K]
    (P : Polynomial K) (S : Set K) (hS : S.Finite) (hP : ∀ s, s ∉ S → P.eval s = 0) :
    P = 0 := by
  classical
  exact by_contra fun hne =>
    (Set.infinite_univ.sdiff hS) (P.roots.toFinset.finite_toSet.subset
      fun s hs => by simpa [Polynomial.mem_roots hne] using hP s hs.2)

private lemma demazure_eval_nonneg_of_ray_ne {hσ : IsToricCone i σ} {ρ : ToricRay σ}
    {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (hγ : γ.IsFaceOf σ)
    (hnot : i (primitiveGenerator hi hσ ρ) ∉ γ) (q : ToricRay γ) :
    0 ≤ e (primitiveGenerator hi (hσ.of_isFaceOf hγ) q) := by
  rw [← primitiveGenerator_faceEmbedding hi hσ hγ q]
  exact ((isDemazureRoot_iff hi hσ ρ e).mp he).2 _ fun heq => hnot <|
    (heq ▸ primitiveGenerator_faceEmbedding hi hσ hγ q) ▸
      q.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hγ) q)

/-- Trivial-orbit case of `[AKZ2012, Proposition 2.1]`: if $p_\rho \notin \gamma$ and
$e \notin \gamma^\perp$, then $H_e$ acts trivially on the torus orbit $O_\gamma$. -/
theorem demazureActPoint_eq_self_of_not_memConePerp {K : Type*} [CommRing K]
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (hγ : γ.IsFaceOf σ) (hnot : i (primitiveGenerator hi hσ ρ) ∉ γ)
    (hnotperp : ¬ MemConePerp hi γ e) {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ)
    (t : K) : demazureActPoint hσ ρ he t x = x := by
  rw [memConePerp_iff_forall_ray hσ hγ] at hnotperp
  push Not at hnotperp
  rcases hnotperp with ⟨q₀, hq₀_ne⟩
  have hq₀_pos : 0 < e (primitiveGenerator hi (hσ.of_isFaceOf hγ) q₀) := by
    have := demazure_eval_nonneg_of_ray_ne he hγ hnot q₀
    omega
  refine toricPoint_ext fun u => ?_
  have hu0 := dualSemigroup_eval_nonneg hσ u ρ
  rw [demazureActPoint_charMonomial]
  by_cases hu : u ∈ dualSemigroupPerp hi σ γ
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro m hm hm0
      have hmle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine mul_eq_zero_of_right _ (torusOrbit_eq_zero_of_notMem hx fun hsh => ?_)
      have hmq := (mem_dualSemigroupPerp_iff_forall_ray hσ hγ _).mp hsh q₀
      rw [demazureShift_coe he u (by omega), AddMonoidHom.add_apply,
        (mem_dualSemigroupPerp_iff_forall_ray hσ hγ u).mp hu q₀, zero_add,
        AddMonoidHom.smul_apply, nsmul_eq_mul] at hmq
      have : (0 : ℤ) < (m : ℤ) := by omega
      nlinarith
    · exact fun h0 => absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  · rw [torusOrbit_eq_zero_of_notMem hx hu]
    rw [mem_dualSemigroupPerp_iff_forall_ray hσ hγ] at hu
    push Not at hu
    rcases hu with ⟨q₁, hq₁_ne⟩
    have hq₁_pos : 0 < u.1 (primitiveGenerator hi (hσ.of_isFaceOf hγ) q₁) := by
      have := (primitiveGenerator_faceEmbedding hi hσ hγ q₁) ▸
        dualSemigroup_eval_nonneg hσ u (faceEmbedding hγ q₁)
      omega
    refine Finset.sum_eq_zero fun m hm => mul_eq_zero_of_right _
      (torusOrbit_eq_zero_of_notMem hx fun hsh => ?_)
    have hmle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmq := (mem_dualSemigroupPerp_iff_forall_ray hσ hγ _).mp hsh q₁
    rw [demazureShift_coe he u (by omega), AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      nsmul_eq_mul] at hmq
    have := demazure_eval_nonneg_of_ray_ne he hγ hnot q₁
    nlinarith

/-- If $e \in \mathfrak{R}_\rho$ is a Demazure root lying in $\gamma^\perp$ for a face
$\gamma \preceq \sigma$, then $\mathrm{cone}(\gamma, \rho)$ is a face of $\sigma$. -/
theorem sup_ray_isFaceOf_of_memConePerp (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (hγ : γ.IsFaceOf σ) (hperp : MemConePerp hi γ e) :
    (γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)}).IsFaceOf σ := by
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational hγ
  have hm_pg := (mem_dualSemigroup_iff_primitiveGenerator hi hσ m).mp hm_mem
  have hp_σ : i (primitiveGenerator hi hσ ρ) ∈ σ := ρ.1.2.le (primitiveGenerator_mem hi hσ ρ)
  have hm_pos : 0 < m (primitiveGenerator hi hσ ρ) := by
    have := hm_pg ρ
    have hne : m (primitiveGenerator hi hσ ρ) ≠ 0 := fun h0 => by
      have h0' := memConePerp_apply hperp (by
        rw [← hm_eq]
        exact ⟨hp_σ, by simp [ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, h0]⟩)
      rw [hi.realCharacter_apply, demazure_self he] at h0'
      norm_num at h0'
    omega
  set α : ℕ := (m (primitiveGenerator hi hσ ρ)).toNat
  set m' : N →+ ℤ := m + α • e
  have hm'_mem : m' ∈ dualSemigroup hi σ :=
    (mem_dualSemigroup_iff_primitiveGenerator hi hσ m').mpr fun q => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
      by_cases hq : q = ρ
      · subst hq
        rw [demazure_self he]
        omega
      · have := hm_pg q
        have := ((isDemazureRoot_iff hi hσ ρ e).mp he).2 q hq
        nlinarith
  set F' := σ ⊓ ofSubmodule (LinearMap.ker (hi.realCharacter m'))
  have hF' : F'.IsFaceOf σ :=
    PointedCone.isFaceOf_inf_ker fun _ hx => (mem_dualSemigroup hi m').mp hm'_mem hx
  suffices hF'_eq : F' = γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)} by rwa [← hF'_eq]
  refine le_antisymm (le_trans ((hσ.of_isFaceOf hF').hull_primitiveGenerator hi).ge ?_)
    (le_inf (sup_le hγ.le (by rw [hull, Submodule.span_le]; simpa)) (sup_le (fun y hy => by
      simp [ofSubmodule, LinearMap.mem_ker, m', map_add, map_nsmul,
        (show hi.realCharacter m y = 0 by rw [← hm_eq] at hy; exact hy.2),
        memConePerp_apply hperp hy]) (by
      rw [hull, Submodule.span_le, Set.singleton_subset_iff]
      have hm'p : m' (primitiveGenerator hi hσ ρ) = 0 := by
        simp only [m', AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul,
          demazure_self he]
        omega
      simp [ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, hm'p])))
  rw [hull, Submodule.span_le]
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  set q : ToricRay σ := faceEmbedding hF' r
  have hpr : primitiveGenerator hi (hσ.of_isFaceOf hF') r = primitiveGenerator hi hσ q :=
    (primitiveGenerator_faceEmbedding ..).symm
  rw [hpr]
  by_cases hq : q = ρ
  · rw [hq]
    exact Submodule.mem_sup_right (subset_hull rfl)
  · have hmemF' : i (primitiveGenerator hi hσ q) ∈ F' :=
      hpr ▸ r.1.2.le (primitiveGenerator_mem hi (hσ.of_isFaceOf hF') r)
    have hm'q : m' (primitiveGenerator hi hσ q) = 0 := by
      have h0 : hi.realCharacter m' (i (primitiveGenerator hi hσ q)) = 0 := hmemF'.2
      rw [hi.realCharacter_apply] at h0
      exact_mod_cast h0
    have hmq : m (primitiveGenerator hi hσ q) = 0 := by
      have := hm_pg q
      have := ((isDemazureRoot_iff hi hσ ρ e).mp he).2 q hq
      simp only [m', AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul] at hm'q
      nlinarith
    exact Submodule.mem_sup_left (by
      rw [← hm_eq]
      exact ⟨hmemF'.1, by simp [ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, hmq]⟩)

private lemma exists_mem_perp_pair_one_of_memConePerp (hσ : IsToricCone i σ) (ρ : ToricRay σ)
    {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (hγ : γ.IsFaceOf σ)
    (hperp : MemConePerp hi γ e) :
    ∃ u₀ : dualSemigroup hi σ,
      u₀ ∈ dualSemigroupPerp hi σ γ ∧ u₀.1 (primitiveGenerator hi hσ ρ) = 1 := by
  classical
  set γ' := γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)}
  obtain ⟨w, hw_mem, hw_eq⟩ := IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi
    hσ.rational (sup_ray_isFaceOf_of_memConePerp hσ ρ he hγ hperp)
  have hw_perp : ∀ y ∈ γ', hi.realCharacter w y = 0 := fun y hy => by
    dsimp only [γ'] at hy
    rw [← hw_eq] at hy
    exact hy.2
  have hw_ρ : w (primitiveGenerator hi hσ ρ) = 0 := by
    have h0 := hw_perp _ (Submodule.mem_sup_right (subset_hull rfl))
    rw [hi.realCharacter_apply] at h0
    exact_mod_cast h0
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  set α : ℕ := Finset.univ.sup fun q : ToricRay σ => (e (primitiveGenerator hi hσ q)).toNat
  set u₀ : N →+ ℤ := -e + α • w
  refine ⟨⟨u₀, (mem_dualSemigroup_iff_primitiveGenerator hi hσ u₀).mpr fun q => by
    rw [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
    have hwq := (mem_dualSemigroup_iff_primitiveGenerator hi hσ w).mp hw_mem q
    by_cases hq : i (primitiveGenerator hi hσ q) ∈ γ'
    · rcases Submodule.mem_sup.mp hq with ⟨y₁, hy₁, y₂, hy₂, hsum⟩
      rcases PointedCone.mem_hull_singleton.mp hy₂ with ⟨c, hc, rfl⟩
      have h1 : 0 ≤ hi.realCharacter (-e) (i (primitiveGenerator hi hσ q)) := by
        rw [← hsum, map_add, map_neg, map_smul, LinearMap.neg_apply,
          memConePerp_apply hperp hy₁, neg_zero, zero_add, smul_eq_mul, LinearMap.neg_apply,
          hi.realCharacter_apply, demazure_self he]
        simp [hc]
      rw [hi.realCharacter_apply, AddMonoidHom.neg_apply] at h1
      have : 0 ≤ -e (primitiveGenerator hi hσ q) := by exact_mod_cast h1
      nlinarith
    · have hwq_ne : w (primitiveGenerator hi hσ q) ≠ 0 := fun h0 => hq <| by
        dsimp only [γ']
        rw [← hw_eq]
        exact ⟨q.1.2.le (primitiveGenerator_mem hi hσ q),
          by simp [ofSubmodule, LinearMap.mem_ker, hi.realCharacter_apply, h0]⟩
      have hα := Finset.le_sup
        (f := fun q : ToricRay σ => (e (primitiveGenerator hi hσ q)).toNat) (Finset.mem_univ q)
      have : 1 ≤ w (primitiveGenerator hi hσ q) := by omega
      have : e (primitiveGenerator hi hσ q) ≤ (α : ℤ) := by omega
      nlinarith⟩,
    mem_dualSemigroupPerp_iff.mpr fun y hy => by
      simp [u₀, map_add, map_neg, map_nsmul, memConePerp_apply hperp hy,
        hw_perp y (Submodule.mem_sup_left hy)],
    by simp [u₀, demazure_self he, hw_ρ]⟩

private lemma demazureActPoint_formula_of_memConePerp {K : Type*} [Field K]
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (hperp : MemConePerp hi γ e) {u₀ : dualSemigroup hi σ}
    (hu₀_γ : u₀ ∈ dualSemigroupPerp hi σ γ) (hu₀_ρ : u₀.1 (primitiveGenerator hi hσ ρ) = 1)
    {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ) :
    let c : K := x (charMonomial K (demazureShift he u₀ 1)) / x (charMonomial K u₀)
    c ≠ 0 ∧ (∀ (t : K) (v : dualSemigroup hi σ), v ∉ dualSemigroupPerp hi σ γ →
        demazureActPoint hσ ρ he t x (charMonomial K v) = 0) ∧
      (∀ (t : K) (v : dualSemigroup hi σ), v ∈ dualSemigroupPerp hi σ γ →
        demazureActPoint hσ ρ he t x (charMonomial K v) =
          x (charMonomial K v) * (1 + c * t) ^ (v.1 (primitiveGenerator hi hσ ρ)).toNat) ∧
      (∀ (t : K) (ht : 1 + c * t ≠ 0), demazureActPoint hσ ρ he t x =
        torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ)
          (Units.mk0 (1 + c * t) ht)) x) := by
  set c : K := x (charMonomial K (demazureShift he u₀ 1)) / x (charMonomial K u₀)
  have hu₀_ne : x (charMonomial K u₀) ≠ 0 := (mem_torusOrbit_iff.mp hx u₀).mp hu₀_γ
  have hnot_γ : ∀ (t : K) (v : dualSemigroup hi σ), v ∉ dualSemigroupPerp hi σ γ →
      demazureActPoint hσ ρ he t x (charMonomial K v) = 0 := fun t v hv => by
    rw [demazureActPoint_charMonomial]
    exact Finset.sum_eq_zero fun m hm => mul_eq_zero_of_right _ (torusOrbit_eq_zero_of_notMem hx
      (demazureShift_notMem_perp he hperp hv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
  have hmem_γ : ∀ (t : K) (v : dualSemigroup hi σ), v ∈ dualSemigroupPerp hi σ γ →
      demazureActPoint hσ ρ he t x (charMonomial K v) =
        x (charMonomial K v) * (1 + c * t) ^ (v.1 (primitiveGenerator hi hσ ρ)).toNat :=
    fun t v _ => by
      set d := (v.1 (primitiveGenerator hi hσ ρ)).toNat
      have hv0 := dualSemigroup_eval_nonneg hσ v ρ
      rw [demazureActPoint_charMonomial, add_comm 1, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hid : demazureShift he v m + m • u₀ = v + m • demazureShift he u₀ 1 := by
        ext n
        rw [AddSubmonoid.coe_add, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul,
          AddSubmonoidClass.coe_nsmul, demazureShift_coe he v (by omega),
          demazureShift_coe he u₀ (by omega)]
        simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
        ring
      have hterm : x (charMonomial K (demazureShift he v m)) =
          x (charMonomial K v) * c ^ m := by
        rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero m hu₀_ne)]
        simpa [charMonomial_add, charMonomial_nsmul, map_mul, map_pow] using
          congrArg (fun w => x (charMonomial K w)) hid
      rw [hterm, one_pow, mul_one, mul_pow]
      ring
  refine ⟨div_ne_zero ((mem_torusOrbit_iff.mp hx _).mp (mem_dualSemigroupPerp_iff.mpr fun y hy => by
      rw [demazureShift_coe he u₀ (by omega), map_add, LinearMap.add_apply,
        mem_dualSemigroupPerp_iff.mp hu₀_γ y hy, one_nsmul, memConePerp_apply hperp hy, add_zero]))
    hu₀_ne, hnot_γ, hmem_γ, fun t ht => toricPoint_ext fun v => ?_⟩
  rw [torusActPoint_charMonomial, oneParamSubgroup_apply]
  by_cases hv : v ∈ dualSemigroupPerp hi σ γ
  · rw [hmem_γ t v hv,
      show ((Units.mk0 (1 + c * t) ht ^ (v.1 (primitiveGenerator hi hσ ρ)) : Kˣ) : K) =
          (1 + c * t) ^ (v.1 (primitiveGenerator hi hσ ρ)).toNat by
        conv_lhs => rw [← Int.toNat_of_nonneg (dualSemigroup_eval_nonneg hσ v ρ)]
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0],
      mul_comm]
  · rw [hnot_γ t v hv, torusOrbit_eq_zero_of_notMem hx hv, mul_zero]

private lemma mem_perp_sup_ray_iff (hσ : IsToricCone i σ) (ρ : ToricRay σ)
    (v : dualSemigroup hi σ) :
    v ∈ dualSemigroupPerp hi σ (γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)}) ↔
      v ∈ dualSemigroupPerp hi σ γ ∧ v.1 (primitiveGenerator hi hσ ρ) = 0 := by
  rw [dualSemigroupPerp_sup, AddSubmonoid.mem_inf]
  exact and_congr_right fun _ => ⟨fun h => eval_eq_zero_of_mem_perp h (subset_hull rfl),
    fun h0 => mem_dualSemigroupPerp_iff.mpr fun y hy => (show hull ℝ
        {i (primitiveGenerator hi hσ ρ)} ≤ ofSubmodule (LinearMap.ker (hi.realCharacter v.1)) by
      rw [hull, Submodule.span_le, Set.singleton_subset_iff]
      simp [LinearMap.mem_ker, hi.realCharacter_apply, h0]) hy⟩

/-- `[AKZ2012, Proposition 2.1]` (Eq. `\eqref{Heorbit_eq}`): when $e \in \mathfrak{R}_\rho$ lies in
$\gamma^\perp$ and $x \in O_\gamma$, the $H_e$-orbit of $x$ lies in $O_\gamma \cup O_{\gamma'}$
(with $\gamma' = \mathrm{cone}(\gamma, \rho)$), meets $O_\gamma$ in $R_\rho \cdot x$, and meets
$O_{\gamma'}$ in a unique point $x'$. -/
theorem akz2012_prop_2_1 {K : Type*} [Field K] (hσ : IsToricCone i σ) (ρ : ToricRay σ)
    {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (hγ : γ.IsFaceOf σ)
    (hperp : MemConePerp hi γ e) {x : ToricPoint K hi σ} (hx : x ∈ torusOrbit K hi σ γ) :
    let γ' := γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)}
    ∃ t₀ : K, t₀ ≠ 0 ∧ demazureActPoint hσ ρ he t₀ x ∈ torusOrbit K hi σ γ' ∧
      ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ∩ torusOrbit K hi σ γ =
        {y | ∃ a : Kˣ,
          y = torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ) a) x}) ∧
      ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ∩ torusOrbit K hi σ γ' =
        {demazureActPoint hσ ρ he t₀ x}) ∧
      ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ⊆
        torusOrbit K hi σ γ ∪ torusOrbit K hi σ γ') := by
  classical
  obtain ⟨u₀, hu₀_γ, hu₀_ρ⟩ := exists_mem_perp_pair_one_of_memConePerp hσ ρ he hγ hperp
  obtain ⟨hc_ne, hnot_γ, hmem_γ, hact_eq⟩ :=
    demazureActPoint_formula_of_memConePerp hσ ρ he hperp hu₀_γ hu₀_ρ hx
  set c : K := x (charMonomial K (demazureShift he u₀ 1)) / x (charMonomial K u₀)
  set γ' := γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)}
  set t₀ : K := -c⁻¹
  have h1ct₀ : 1 + c * t₀ = 0 := by simp [t₀, mul_inv_cancel₀ hc_ne]
  have h1ct_ne : ∀ t : K, t ≠ t₀ → 1 + c * t ≠ 0 := fun t ht h0 => ht <| by
    have : c * t = -1 := by linear_combination h0
    rw [← one_mul t, ← inv_mul_cancel₀ hc_ne, mul_assoc, this]
    simp [t₀]
  have hx'_orb : demazureActPoint hσ ρ he t₀ x ∈ torusOrbit K hi σ γ' :=
    mem_torusOrbit_iff.mpr fun v => by
      rw [mem_perp_sup_ray_iff hσ ρ v]
      by_cases hv : v ∈ dualSemigroupPerp hi σ γ
      · rw [hmem_γ t₀ v hv, h1ct₀]
        have hv0 := dualSemigroup_eval_nonneg hσ v ρ
        by_cases hvp : v.1 (primitiveGenerator hi hσ ρ) = 0
        · simp [hv, hvp, (mem_torusOrbit_iff.mp hx v).mp hv]
        · simp [hv, hvp, zero_pow (show (v.1 (primitiveGenerator hi hσ ρ)).toNat ≠ 0 by omega)]
      · rw [hnot_γ t₀ v hv]
        simp [hv]
  have hdisj : Disjoint (torusOrbit K hi σ γ) (torusOrbit K hi σ γ') :=
    Set.disjoint_left.mpr fun y hy₁ hy₂ => (mem_torusOrbit_iff.mp hy₁ u₀).mp hu₀_γ <|
      torusOrbit_eq_zero_of_notMem hy₂ <| by
        rw [mem_perp_sup_ray_iff]
        intro h
        omega
  refine ⟨t₀, neg_ne_zero.mpr (inv_ne_zero hc_ne), hx'_orb, ?_, ?_, fun _ ⟨t, ht⟩ =>
    ht ▸ if h : t = t₀ then Or.inr (h ▸ hx'_orb)
      else Or.inl (hact_eq t (h1ct_ne t h) ▸ (torusActPoint_mem_torusOrbit_iff _).mpr hx)⟩
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨t, ht⟩, hy_γ⟩ => ?_, fun ⟨a, ha⟩ => ?_⟩
    · have hne : t ≠ t₀ := fun h => Set.disjoint_left.mp hdisj hy_γ (ht ▸ h ▸ hx'_orb)
      exact ⟨Units.mk0 (1 + c * t) (h1ct_ne t hne), ht.trans (hact_eq t (h1ct_ne t hne))⟩
    · refine ⟨⟨((a : K) - 1) / c, ha.trans ?_⟩,
        ha ▸ (torusActPoint_mem_torusOrbit_iff _).mpr hx⟩
      have h1ct : 1 + c * (((a : K) - 1) / c) = (a : K) := by
        rw [mul_div_cancel₀ _ hc_ne]
        ring
      rw [hact_eq _ (h1ct.symm ▸ Units.ne_zero a)]
      congr 2
      exact Units.ext h1ct.symm
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨t, ht_eq⟩, hy_γ'⟩ => ?_, fun h => h ▸ ⟨⟨t₀, rfl⟩, hx'_orb⟩⟩
    by_cases ht : t = t₀
    · rw [ht_eq, ht]
    · exact absurd ((ht_eq.trans (hact_eq t (h1ct_ne t ht))).symm ▸
        (torusActPoint_mem_torusOrbit_iff _).mpr hx) (Set.disjoint_right.mp hdisj hy_γ')

private lemma demazureActPoint_eval_poly {K : Type*} [CommRing K] (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e) (x : ToricPoint K hi σ)
    (f : ToricRing K hi σ) :
    ∃ P : Polynomial K, ∀ t : K, demazureActPoint hσ ρ he t x f = P.eval t :=
  toricRing_induction_linear
    (P := fun f => ∃ P : Polynomial K, ∀ t : K, demazureActPoint hσ ρ he t x f = P.eval t)
    ⟨0, fun _ => by simp⟩
    (fun _ _ ⟨Pa, ha⟩ ⟨Pb, hb⟩ => ⟨Pa + Pb, fun t => by simp [map_add, ha t, hb t]⟩)
    (fun u c => ⟨∑ m ∈ Finset.range ((u.1 (primitiveGenerator hi hσ ρ)).toNat + 1),
      Polynomial.C (c * (Nat.choose (u.1 (primitiveGenerator hi hσ ρ)).toNat m : K) *
        x (charMonomial K (demazureShift he u m))) * Polynomial.X ^ m, fun t => by
      rw [show AddMonoidAlgebra.single u c = c • charMonomial K u by
        simp [charMonomial_def, AddMonoidAlgebra.smul_single], map_smul, smul_eq_mul,
        demazureActPoint_charMonomial, Finset.mul_sum]
      change _ = Polynomial.evalRingHom t _
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp; ring⟩) f

/-- Over a field of characteristic zero, the Zariski closure of the $R_\rho$-orbit of
$x \in O_\gamma$ coincides with its $H_e$-orbit whenever
$e \in \mathfrak{R}_\rho \cap \gamma^\perp$. -/
theorem zariskiClosure_oneParamOrbit_eq_demazureOrbit {K : Type*} [Field K] [CharZero K]
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (hγ : γ.IsFaceOf σ) (hperp : MemConePerp hi γ e) {x : ToricPoint K hi σ}
    (hx : x ∈ torusOrbit K hi σ γ) :
    zariskiClosure
        {y | ∃ a : Kˣ,
          y = torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ) a) x} =
      {y | ∃ t : K, y = demazureActPoint hσ ρ he t x} := by
  classical
  obtain ⟨u₀, hu₀_γ, hu₀_ρ⟩ := exists_mem_perp_pair_one_of_memConePerp hσ ρ he hγ hperp
  obtain ⟨hc_ne, hnot_γ, hmem_γ, hact_eq⟩ :=
    demazureActPoint_formula_of_memConePerp hσ ρ he hperp hu₀_γ hu₀_ρ hx
  set c : K := x (charMonomial K (demazureShift he u₀ 1)) / x (charMonomial K u₀)
  refine Set.Subset.antisymm (fun y hy => ?_)
    (fun _ ⟨t, ht⟩ => ht ▸ (mem_zariskiClosure_iff ..).mpr fun f hf => by
      obtain ⟨P, hP⟩ := demazureActPoint_eval_poly hσ ρ he x f
      have hP0 : P = 0 :=
        poly_eq_zero_of_eval_sdiff P {-c⁻¹} (Set.finite_singleton _) fun s hs => by
          have h1cs : 1 + c * s ≠ 0 := fun h0 => hs <| Set.mem_singleton_iff.mpr <| by
            have : c * s = -1 := by linear_combination h0
            rw [← one_mul s, ← inv_mul_cancel₀ hc_ne, mul_assoc, this]
            ring
          rw [← hP s]
          exact hf _ ⟨Units.mk0 (1 + c * s) h1cs, hact_eq s h1cs⟩
      rw [hP t, hP0, Polynomial.eval_zero])
  have hy_cl : y ∈ torusOrbitClosure K hi σ γ := zariskiClosure_minimal
    (fun _ hz => by
      rcases hz with ⟨_, rfl⟩
      exact torusOrbit_subset_torusOrbitClosure hγ.le
        ((torusActPoint_mem_torusOrbit_iff _).mpr hx))
    (isZariskiClosed_torusOrbitClosure K hi σ γ) hy
  have hu₀_ne : x (charMonomial K u₀) ≠ 0 := (mem_torusOrbit_iff.mp hx u₀).mp hu₀_γ
  set α : K := y (charMonomial K u₀) / x (charMonomial K u₀)
  refine ⟨(α - 1) / c, toricPoint_ext fun v => ?_⟩
  have h1ct : 1 + c * ((α - 1) / c) = α := by rw [mul_div_cancel₀ _ hc_ne]; ring
  by_cases hv : v ∈ dualSemigroupPerp hi σ γ
  · rw [hmem_γ _ v hv, h1ct]
    set d := (v.1 (primitiveGenerator hi hσ ρ)).toNat
    let f : ToricRing K hi σ := (x (charMonomial K u₀)) ^ d • charMonomial K v -
      x (charMonomial K v) • (charMonomial K u₀) ^ d
    have hyf : y f = 0 := (mem_zariskiClosure_iff.mp hy) f fun _ hz => by
      rcases hz with ⟨a, rfl⟩
      simp only [f, map_sub, map_smul, map_pow, torusActPoint_charMonomial,
        oneParamSubgroup_apply, hu₀_ρ, zpow_one, smul_eq_mul]
      rw [show ((a ^ (v.1 (primitiveGenerator hi hσ ρ)) : Kˣ) : K) = (a : K) ^ d by
        conv_lhs => rw [← Int.toNat_of_nonneg (dualSemigroup_eval_nonneg hσ v ρ)]
        rw [zpow_natCast, Units.val_pow_eq_pow_val], mul_pow]
      ring
    simp only [f, map_sub, map_smul, map_pow, smul_eq_mul, sub_eq_zero] at hyf
    dsimp only [α]
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero d hu₀_ne), mul_comm]
    exact hyf
  · rw [hnot_γ _ v hv]
    exact (mem_torusOrbitClosure_iff hγ.le).mp hy_cl v hv

/-- Two distinct torus orbits $(O_\gamma, O_{\gamma'})$ of faces $\gamma, \gamma' \preceq \sigma$
are $H_e$-connected (Eq. `\eqref{Heorbit_eq}`) if $\gamma \ne \gamma'$, $O_\gamma$ is nonempty,
and for every $x \in O_\gamma$, the $H_e$-orbit of $x$ lies in $O_\gamma \cup O_{\gamma'}$, meets
$O_\gamma$ in $R_\rho \cdot x$, and meets $O_{\gamma'}$ in a unique point. -/
def IsDemazureConnected (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (γ γ' : PointedCone ℝ V) : Prop :=
  γ.IsFaceOf σ ∧ γ'.IsFaceOf σ ∧ γ ≠ γ' ∧ (torusOrbit K hi σ γ).Nonempty ∧
    ∀ x ∈ torusOrbit K hi σ γ,
      ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ∩ torusOrbit K hi σ γ =
        {y | ∃ a : Kˣ,
          y = torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ) a) x}) ∧
      (∃ x' ∈ torusOrbit K hi σ γ',
        {y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ∩ torusOrbit K hi σ γ' = {x'}) ∧
      ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ⊆
        torusOrbit K hi σ γ ∪ torusOrbit K hi σ γ')

/-- Definitional unfolding of `IsDemazureConnected`. -/
theorem isDemazureConnected_iff (K : Type*) [CommRing K] (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ}
    (he : IsDemazureRoot hi hσ ρ e) (γ γ' : PointedCone ℝ V) :
    IsDemazureConnected K hi hσ ρ he γ γ' ↔
      γ.IsFaceOf σ ∧ γ'.IsFaceOf σ ∧ γ ≠ γ' ∧ (torusOrbit K hi σ γ).Nonempty ∧
        ∀ x ∈ torusOrbit K hi σ γ,
          ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ∩ torusOrbit K hi σ γ =
            {y | ∃ a : Kˣ,
              y = torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ) a) x}) ∧
          (∃ x' ∈ torusOrbit K hi σ γ',
            {y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ∩ torusOrbit K hi σ γ' = {x'}) ∧
          ({y | ∃ t : K, y = demazureActPoint hσ ρ he t x} ⊆
            torusOrbit K hi σ γ ∪ torusOrbit K hi σ γ') := by rfl

/-- `[AKZ2012, Lemma 2.2]` (Eq. `\eqref{idempHe_lemeq}`): for faces $\gamma, \gamma' \preceq
\sigma$, the pair $(O_\gamma, O_{\gamma'})$ is $H_e$-connected if and only if
$p_\rho \notin \gamma$, $\gamma' = \mathrm{cone}(\gamma, \rho)$, and $e \in \gamma^\perp$. -/
theorem akz2012_lemma_2_2 {K : Type*} [Field K] [CharZero K] {γ' : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (hγ : γ.IsFaceOf σ) (hγ' : γ'.IsFaceOf σ) :
    IsDemazureConnected K hi hσ ρ he γ γ' ↔
      i (primitiveGenerator hi hσ ρ) ∉ γ ∧
      γ' = γ ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)} ∧ MemConePerp hi γ e := by
  classical
  refine ⟨fun ⟨_, _, hne, _, hconn⟩ => ?_, fun ⟨hnot_ρ, hEq, hperp⟩ => by
    subst hEq
    refine ⟨hγ, hγ', fun heq => hnot_ρ (heq ▸ Submodule.mem_sup_right (subset_hull rfl)),
      ⟨distinguishedPoint K hi σ γ hγ.le, distinguishedPoint_mem_torusOrbit hγ.le⟩, fun x hx => ?_⟩
    obtain ⟨t₀, _, hx'_orb, h1, h2, h3⟩ := akz2012_prop_2_1 hσ ρ he hγ hperp hx
    exact ⟨h1, ⟨demazureActPoint hσ ρ he t₀ x, hx'_orb, h2⟩, h3⟩⟩
  set x := distinguishedPoint K hi σ γ hγ.le
  have hx : x ∈ torusOrbit K hi σ γ := distinguishedPoint_mem_torusOrbit hγ.le
  obtain ⟨hmeet_γ, ⟨x', hx'_orb, hmeet_γ'⟩, hsub⟩ := hconn x hx
  have hx'mem : x' ∈ {y | ∃ t : K, y = demazureActPoint hσ ρ he t x} :=
    ((hmeet_γ'.symm ▸ Set.mem_singleton x') : _ ∈ _ ∩ torusOrbit K hi σ γ').1
  have hnot_ρ : i (primitiveGenerator hi hσ ρ) ∉ γ := fun hmem_ρ => by
    have hfix : ∀ a : Kˣ,
        torusActPoint (oneParamSubgroup K (primitiveGenerator hi hσ ρ) a) x = x :=
      fun a => toricPoint_ext fun u => by
        rw [torusActPoint_charMonomial, oneParamSubgroup_apply]
        by_cases hu : u ∈ dualSemigroupPerp hi σ γ
        · simp [eval_eq_zero_of_mem_perp hu hmem_ρ]
        · rw [distinguishedPoint_charMonomial_of_notMem hγ.le hu, mul_zero]
    have htwo : ∀ t : K,
        demazureActPoint hσ ρ he t x = x ∨ demazureActPoint hσ ρ he t x = x' := fun t => by
      rcases hsub ⟨t, rfl⟩ with ht_γ | ht_γ'
      · have hm : demazureActPoint hσ ρ he t x ∈
            {y | ∃ s : K, y = demazureActPoint hσ ρ he s x} ∩ torusOrbit K hi σ γ :=
          ⟨⟨t, rfl⟩, ht_γ⟩
        rw [hmeet_γ] at hm
        rcases hm with ⟨a, ha⟩
        exact Or.inl (ha.trans (hfix a))
      · have hm : demazureActPoint hσ ρ he t x ∈
            {y | ∃ s : K, y = demazureActPoint hσ ρ he s x} ∩ torusOrbit K hi σ γ' :=
          ⟨⟨t, rfl⟩, ht_γ'⟩
        rw [hmeet_γ'] at hm
        exact Or.inr hm
    have hxx' : x = x' := toricPoint_ext fun u => by
      obtain ⟨P, hP⟩ := demazureActPoint_eval_poly hσ ρ he x (charMonomial K u)
      let Q := (P - Polynomial.C (x (charMonomial K u))) *
        (P - Polynomial.C (x' (charMonomial K u)))
      have hQ0 : Q = 0 := poly_eq_zero_of_eval_sdiff Q ∅ Set.finite_empty fun t _ => by
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, ← hP t]
        rcases htwo t with h | h <;> simp [h]
      rcases hx'mem with ⟨t₁, ht₁⟩
      rcases mul_eq_zero.mp hQ0 with h | h
      · rw [ht₁, hP t₁, sub_eq_zero.mp h, Polynomial.eval_C]
      · rw [show x (charMonomial K u) = P.eval 0 by rw [← hP 0, demazureActPoint_zero],
          sub_eq_zero.mp h, Polynomial.eval_C]
    exact hne (torusOrbit_eq_of_mem hσ hγ hγ' hx (hxx' ▸ hx'_orb))
  have hperp : MemConePerp hi γ e := by_contra fun hnp => by
    rcases hx'mem with ⟨t₁, ht₁⟩
    rw [demazureActPoint_eq_self_of_not_memConePerp hσ ρ he hγ hnot_ρ hnp hx t₁] at ht₁
    exact hne (torusOrbit_eq_of_mem hσ hγ hγ' hx (ht₁ ▸ hx'_orb))
  obtain ⟨_, _, _, _, _, hsub'⟩ := akz2012_prop_2_1 hσ ρ he hγ hperp hx
  rcases hsub' hx'mem with h1 | h2
  · exact absurd (torusOrbit_eq_of_mem hσ hγ hγ' h1 hx'_orb) hne
  · exact ⟨hnot_ρ, torusOrbit_eq_of_mem hσ hγ'
      (sup_ray_isFaceOf_of_memConePerp hσ ρ he hγ hperp) hx'_orb h2, hperp⟩

/-- Reverse orbit-transition lemma for `[AKZ2012, Proposition 2.1]`: if $p_\rho \in \beta$,
$x \in O_\beta$, and $y = H_e(t) \cdot x \in O_{\beta'}$ is distinct from $x$, then
$p_\rho \notin \beta'$, $e \in (\beta')^\perp$, and $\beta = \mathrm{cone}(\beta', \rho)$. -/
theorem demazureActPoint_of_ray_mem {K : Type*} [Field K] {β β' : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (ρ : ToricRay σ) {e : N →+ ℤ} (he : IsDemazureRoot hi hσ ρ e)
    (hβ : β.IsFaceOf σ) (hβ' : β'.IsFaceOf σ)
    (hmem_ρ : i (primitiveGenerator hi hσ ρ) ∈ β) {x : ToricPoint K hi σ}
    (hx : x ∈ torusOrbit K hi σ β) {t : K}
    (hy : demazureActPoint hσ ρ he t x ∈ torusOrbit K hi σ β')
    (hne : demazureActPoint hσ ρ he t x ≠ x) :
    i (primitiveGenerator hi hσ ρ) ∉ β' ∧ MemConePerp hi β' e ∧
      β = β' ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)} := by
  set y := demazureActPoint hσ ρ he t x
  have hx_eq : x = demazureActPoint hσ ρ he (-t) y := by
    simp only [y, ← demazureActPoint_add, add_neg_cancel, demazureActPoint_zero]
  have hnot_ρ' : i (primitiveGenerator hi hσ ρ) ∉ β' := fun hmem_ρ' => hne <|
    toricPoint_ext fun u => by
      by_cases hu : u ∈ dualSemigroupPerp hi σ β
      · simp [y, demazureActPoint_charMonomial, eval_eq_zero_of_mem_perp hu hmem_ρ]
      · have hu' : u ∉ dualSemigroupPerp hi σ β' := fun h => hu <|
          (mem_torusOrbit_iff.mp hx u).mpr <|
            (show x (charMonomial K u) = y (charMonomial K u) by
              rw [hx_eq]
              simp [demazureActPoint_charMonomial, eval_eq_zero_of_mem_perp h hmem_ρ']).symm ▸
              (mem_torusOrbit_iff.mp hy u).mp h
        rw [torusOrbit_eq_zero_of_notMem hy hu', torusOrbit_eq_zero_of_notMem hx hu]
  have hperp' : MemConePerp hi β' e := by_contra fun hnp => hne <|
    (hx_eq.symm ▸ demazureActPoint_eq_self_of_not_memConePerp
      hσ ρ he hβ' hnot_ρ' hnp hy (-t)).symm
  set β₁ := β' ⊔ hull ℝ {i (primitiveGenerator hi hσ ρ)}
  have hβ₁ : β₁.IsFaceOf σ := sup_ray_isFaceOf_of_memConePerp hσ ρ he hβ' hperp'
  obtain ⟨_, _, _, _, _, hsub⟩ := akz2012_prop_2_1 hσ ρ he hβ' hperp' hy
  have hx_in : x ∈ torusOrbit K hi σ β' ∪ torusOrbit K hi σ β₁ := hsub ⟨-t, hx_eq⟩
  rcases hx_in with hx_β' | hx_sup
  · exact absurd (torusOrbit_eq_of_mem hσ hβ hβ' hx hx_β' ▸ hmem_ρ) hnot_ρ'
  · exact ⟨hnot_ρ', hperp', torusOrbit_eq_of_mem hσ hβ hβ₁ hx hx_sup⟩

end Section81AKZ

end Papers.arxiv_2510_16638

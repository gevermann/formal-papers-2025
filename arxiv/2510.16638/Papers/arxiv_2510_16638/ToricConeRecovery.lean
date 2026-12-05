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

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.RootMonoid
public import Papers.arxiv_2510_16638.SemidirectProduct
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Face

import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.Basic
import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Toric Cone Recovery and Demazure-Root Comultiplication Closure

Helper module supporting Section 5 of Nistiuk and Zaitseva, *Root monoids and active algebraic
groups* (`arXiv:2510.16638`), proved using standard Lean axioms:

- **Minkowski–Weyl toric cone recovery**: `algebraWeightSemigroup`,
  `mem_algebraWeightSemigroup_iff`, `fg_algebraWeightSemigroup`,
  `saturated_algebraWeightSemigroup`, `dualSemigroup_le_imp_cone_le`, and
  `toric_cone_of_graded_loc_subalgebra`, recovering a toric cone $\sigma$ with face
  $\tau \preceq \sigma$ from a normal finitely generated $\mathbb{T}$-graded subalgebra
  $A \subseteq K[S_\tau]$ whose localization away from a character monomial equals $K[S_\tau]$.
- **Demazure-root comultiplication closure**: `leftRootDerivation`, `rightRootDerivation`,
  `isCompatibleRootFamily_of_comul_closed`, `toricRing_invariant_under_rootDerivations`, and
  `rootComulAlgHom_eq_semidirectComulAlgHom`, showing that comultiplication closure of
  $K[S_\sigma] \subseteq K[S_\tau]$ produces a compatible family of Demazure roots, invariance
  under the associated root derivations, and agreement of the root-monoid and semidirect-product
  comultiplications.
-/

public section

open scoped TensorProduct
open TauCeti.Toric

namespace Papers.arxiv_2510_16638

section ToricConeRecovery

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The weight semigroup $S_A = \{u \in S_\tau \mid \chi^u \in A\}$ of a $\mathbb{T}$-invariant
subalgebra $A \subseteq K[S_\tau]$. -/
def algebraWeightSemigroup (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (A : Subalgebra K (ToricRing K hi τ)) : AddSubmonoid (N →+ ℤ) where
  carrier := {m | ∃ h : m ∈ dualSemigroup hi τ, charMonomial K ⟨m, h⟩ ∈ A}
  zero_mem' := ⟨zero_mem _, by
    change charMonomial K (0 : dualSemigroup hi τ) ∈ A
    rw [charMonomial_zero]; exact A.one_mem⟩
  add_mem' := by
    rintro m₁ m₂ ⟨h₁, hm₁⟩ ⟨h₂, hm₂⟩
    refine ⟨add_mem h₁ h₂, ?_⟩
    have hmul := A.mul_mem hm₁ hm₂
    rwa [← charMonomial_add] at hmul

@[simp]
theorem mem_algebraWeightSemigroup_iff {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} {A : Subalgebra K (ToricRing K hi τ)} {m : N →+ ℤ} :
    m ∈ algebraWeightSemigroup K A ↔
      ∃ h : m ∈ dualSemigroup hi τ, charMonomial K ⟨m, h⟩ ∈ A := by
  rfl

private theorem toricRing_eq_sum_support {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (f : ToricRing K hi τ) :
    f = ∑ u ∈ f.coeff.support, (f.coeff u) • charMonomial K u := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
  rw [AddMonoidAlgebra.coeff_sum,
    show (∑ u ∈ f.coeff.support, (f.coeff u • charMonomial K u).coeff) v =
      ∑ u ∈ f.coeff.support, (f.coeff u • charMonomial K u).coeff v from
      map_sum (Finsupp.applyAddHom v) _ _]
  by_cases hv : v ∈ f.coeff.support
  · rw [Finset.sum_eq_single v]
    · simp [charMonomial_def, AddMonoidAlgebra.coeff_single]
    · intro u _ huv
      simp [charMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne huv.symm]
    · intro h; exact absurd hv h
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hv
    · intro u hu
      simp [charMonomial_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun h : v = u => hv (h ▸ hu))]

private theorem mem_subalgebra_iff_support_weight {K : Type*} [Field K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} {A : Subalgebra K (ToricRing K hi τ)}
    (hgrad : ∀ f ∈ A, ∀ u : dualSemigroup hi τ, AddMonoidAlgebra.single u (f.coeff u) ∈ A)
    (f : ToricRing K hi τ) :
    f ∈ A ↔ ∀ u ∈ f.coeff.support, u.1 ∈ algebraWeightSemigroup K A := by
  constructor
  · intro hf u hu
    have hne : f.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
    have hsingle : AddMonoidAlgebra.single u (f.coeff u) ∈ A := hgrad f hf u
    refine ⟨u.2, ?_⟩
    have hsmul := A.smul_mem hsingle (f.coeff u)⁻¹
    rwa [AddMonoidAlgebra.smul_single, smul_eq_mul, inv_mul_cancel₀ hne, ← charMonomial_def]
      at hsmul
  · intro hsupp
    rw [toricRing_eq_sum_support f]
    refine A.sum_mem fun u hu => A.smul_mem ?_ (f.coeff u)
    obtain ⟨_, hmem⟩ := hsupp u hu
    exact hmem

/-- A finitely generated $\mathbb{T}$-invariant subalgebra $A \subseteq K[S_\tau]$ over a field $K$
has a finitely generated weight semigroup $S_A$. -/
theorem fg_algebraWeightSemigroup {K : Type*} [Field K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} {A : Subalgebra K (ToricRing K hi τ)}
    (hft : Algebra.FiniteType K A)
    (hgrad : ∀ f ∈ A, ∀ u : dualSemigroup hi τ, AddMonoidAlgebra.single u (f.coeff u) ∈ A) :
    (algebraWeightSemigroup K A).FG := by
  classical
  obtain ⟨T, hT⟩ := hft.out
  let G : Finset (N →+ ℤ) :=
    T.biUnion fun a => (a.1 : ToricRing K hi τ).coeff.support.image Subtype.val
  rw [AddSubmonoid.fg_iff]
  refine ⟨(G : Set (N →+ ℤ)), le_antisymm ?_ ?_, G.finite_toSet⟩
  · rw [AddSubmonoid.closure_le]
    intro m hm
    simp only [G, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hm
    rcases hm with ⟨a, _, hm'⟩
    rcases Finset.mem_image.mp hm' with ⟨u, hu, rfl⟩
    exact (mem_subalgebra_iff_support_weight hgrad a.1).mp a.2 u hu
  · let S₀ : AddSubmonoid (N →+ ℤ) := AddSubmonoid.closure (G : Set (N →+ ℤ))
    let B : Subalgebra K (ToricRing K hi τ) :=
      { carrier := {f | ∀ u ∈ f.coeff.support, u.1 ∈ S₀}
        mul_mem' := fun {f g} hf hg u hu => by
          have hne : (f * g).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
          rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
          obtain ⟨u₁, hu₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Finsupp.sum] at hne₁
          obtain ⟨u₂, hu₂, hne₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne₁
          have hadd : u₁ + u₂ = u := by
            by_contra h
            exact hne₂ (ite_eq_right_iff.mpr fun hc => absurd hc h)
          rw [← hadd]
          exact add_mem (hf u₁ hu₁) (hg u₂ hu₂)
        one_mem' := fun u hu => by
          have h1 : u = 0 := by
            have hne : (AddMonoidAlgebra.single (0 : dualSemigroup hi τ) (1 : K)).coeff u ≠ 0 :=
              Finsupp.mem_support_iff.mp hu
            rw [AddMonoidAlgebra.coeff_single] at hne
            by_contra hne0; exact hne (Finsupp.single_eq_of_ne hne0)
          exact h1 ▸ zero_mem S₀
        add_mem' := fun {f g} hf hg u hu =>
          (Finset.mem_union.mp
            (Finsupp.support_add (by simpa [AddMonoidAlgebra.coeff_add] using hu))).elim
            (hf u) (hg u)
        zero_mem' := fun _ hu => by simp at hu
        algebraMap_mem' := fun c u hu => by
          have h1 : u = 0 := by
            have hne := Finsupp.mem_support_iff.mp hu
            rw [Algebra.algebraMap_eq_smul_one,
              show c • (1 : ToricRing K hi τ) = AddMonoidAlgebra.single 0 c by
                change c • AddMonoidAlgebra.single 0 (1 : K) = _
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
              AddMonoidAlgebra.coeff_single] at hne
            by_contra hne0; exact hne (Finsupp.single_eq_of_ne hne0)
          exact h1 ▸ zero_mem S₀ }
    have hAB : A ≤ B := fun f hf => by
      have hsub : Algebra.adjoin K (A.val '' (T : Set A)) ≤ B := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨a, haT, rfl⟩ u hu
        refine AddSubmonoid.subset_closure ?_
        simp only [G, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨a, haT, u, hu, rfl⟩
      exact hsub (by rw [← AlgHom.map_adjoin]; exact ⟨⟨f, hf⟩, by rw [hT]; trivial, rfl⟩)
    intro m ⟨hm_τ, hmA⟩
    exact hAB hmA ⟨m, hm_τ⟩ (by
      rw [charMonomial_def, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]; exact one_ne_zero)

/-- Saturation of `algebraWeightSemigroup K A` when $A$ is integrally closed and its character
monomials generate the lattice $M$. -/
theorem saturated_algebraWeightSemigroup {K : Type*} [Field K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} {A : Subalgebra K (ToricRing K hi τ)}
    (hnorm : IsIntegrallyClosed A)
    (hspan : ∀ m : N →+ ℤ, ∃ u v : dualSemigroup hi τ,
      charMonomial K u ∈ A ∧ charMonomial K v ∈ A ∧ u.1 - v.1 = m)
    {m : N →+ ℤ} {d : ℕ} (hd : 0 < d) (hdm : d • m ∈ algebraWeightSemigroup K A) :
    m ∈ algebraWeightSemigroup K A := by
  obtain ⟨hdm_τ, hdmA⟩ := hdm
  have hm_τ : m ∈ dualSemigroup hi τ := mem_dualSemigroup_of_nsmul_mem hi hd hdm_τ
  let u_m : dualSemigroup hi τ := ⟨m, hm_τ⟩
  obtain ⟨u, v, huA, hvA, huv⟩ := hspan m
  have huv_eq : u = v + u_m := by
    ext n
    have h := congrArg (fun f : N →+ ℤ => f n) huv
    simp only [AddMonoidHom.sub_apply] at h
    change u.1 n = v.1 n + m n
    omega
  have hchar_eq : charMonomial K u = charMonomial K v * charMonomial K u_m := by
    rw [huv_eq, charMonomial_add]
  have hv_ne : charMonomial K v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : ToricRing K hi τ => f.coeff v) h0
    simp [charMonomial_def] at h1
  let a_u : A := ⟨charMonomial K u, huA⟩
  let a_v : A := ⟨charMonomial K v, hvA⟩
  let a_dm : A := ⟨charMonomial K (d • u_m), hdmA⟩
  have hav_ne : a_v ≠ 0 := fun h => hv_ne (congrArg Subtype.val h)
  have hpow : a_u ^ d = a_v ^ d * a_dm := by
    apply Subtype.ext
    change (charMonomial K u) ^ d = (charMonomial K v) ^ d * charMonomial K (d • u_m)
    rw [← charMonomial_nsmul, ← charMonomial_nsmul, ← charMonomial_add, huv_eq, nsmul_add]
  let x : FractionRing A :=
    IsLocalization.mk' (FractionRing A) a_u ⟨a_v, mem_nonZeroDivisors_of_ne_zero hav_ne⟩
  have hx_pow : x ^ d = algebraMap A (FractionRing A) a_dm := by
    have hmul_x : x * algebraMap A (FractionRing A) a_v = algebraMap A (FractionRing A) a_u :=
      IsLocalization.mk'_spec (FractionRing A) a_u ⟨a_v, mem_nonZeroDivisors_of_ne_zero hav_ne⟩
    have hpow_eq : (x ^ d) * (algebraMap A (FractionRing A) a_v) ^ d =
        algebraMap A (FractionRing A) a_dm * (algebraMap A (FractionRing A) a_v) ^ d := by
      rw [← mul_pow, hmul_x, ← map_pow, hpow, map_mul, map_pow, mul_comm]
    have hav_f_ne : (algebraMap A (FractionRing A) a_v) ^ d ≠ 0 :=
      pow_ne_zero d (fun h => hav_ne (IsFractionRing.injective A (FractionRing A)
        (h.trans (map_zero _).symm)))
    exact mul_right_cancel₀ hav_f_ne hpow_eq
  have hint : IsIntegral A x := by
    refine ⟨Polynomial.X ^ d - Polynomial.C a_dm, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C a_dm (Nat.ne_of_gt hd)
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hx_pow]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := FractionRing A)).mp hint
  have hya : y * a_v = a_u := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hy]
    exact IsLocalization.mk'_spec (FractionRing A) a_u ⟨a_v, mem_nonZeroDivisors_of_ne_zero hav_ne⟩
  have hy_val : (y : ToricRing K hi τ) * charMonomial K v =
      charMonomial K u_m * charMonomial K v := by
    have h1 := congrArg Subtype.val hya
    change (y : ToricRing K hi τ) * charMonomial K v = charMonomial K u at h1
    rw [h1, hchar_eq, mul_comm]
  have hy_eq : (y : ToricRing K hi τ) = charMonomial K u_m :=
    mul_right_cancel₀ hv_ne hy_val
  exact ⟨hm_τ, hy_eq ▸ y.2⟩

private theorem clear_denoms_fin_rat {α : Type*} [Finite α] (v : α → ℚ) :
    ∃ (D : ℕ) (w : α → ℤ), 0 < D ∧ ∀ j, (w j : ℚ) = (D : ℚ) * v j := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let D : ℕ := ∏ j : α, (v j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (v j).den_pos
  have hex : ∀ j : α, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * v j := fun j => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun a => (v a).den) (Finset.mem_univ j)
    refine ⟨(k : ℤ) * (v j).num, ?_⟩
    have hden : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).den_ne_zero
    have hrat : v j = ((v j).num : ℚ) / ((v j).den : ℚ) := (Rat.num_div_den (v j)).symm
    have hD_eq : (D : ℚ) = ((v j).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
    conv_rhs => rw [hrat, hD_eq]
    field_simp [hden]
    push_cast; rfl
  exact ⟨D, fun j => (hex j).choose, hD, fun j => (hex j).choose_spec⟩

/-- **Lattice-rational cone containment from dual semigroups**: if $\tau_1, \tau_2$ are
lattice-rational cones in an integral lattice with $S_{\tau_2} \le S_{\tau_1}$, then
$\tau_1 \le \tau_2$. -/
theorem dualSemigroup_le_imp_cone_le (hi : IsIntegralLattice i) {τ₁ τ₂ : PointedCone ℝ V}
    (hτ₁ : IsLatticeRational i τ₁) (hτ₂ : IsLatticeRational i τ₂)
    (hle : dualSemigroup hi τ₂ ≤ dualSemigroup hi τ₁) :
    τ₁ ≤ τ₂ := by
  classical
  have := hi.free
  have := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  let ι := Module.Free.ChooseBasisIndex ℤ N
  let _ : Fintype ι := Fintype.ofFinite ι
  let embQ : N →+ (ι → ℚ) :=
    { toFun := fun n j => (b.repr n j : ℚ)
      map_zero' := by ext j; simp
      map_add' := fun x y => by ext j; simp }
  let liftR : (ι → ℚ) →+ V :=
    { toFun := fun v => ∑ j : ι, (v j : ℝ) • i (b j)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Pi.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib] }
  have hliftR_embQ : ∀ n : N, liftR (embQ n) = i n := fun n => by
    change ∑ j : ι, ((b.repr n j : ℚ) : ℝ) • i (b j) = i n
    simp only [Rat.cast_intCast]
    conv_rhs => rw [← b.sum_repr n]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]
  obtain ⟨s₁, rfl⟩ := isLatticeRational_iff.mp hτ₁
  obtain ⟨s₂, rfl⟩ := isLatticeRational_iff.mp hτ₂
  rw [PointedCone.hull, Submodule.span_le]
  rintro _ ⟨n, hn, rfl⟩
  let C₂Q : PointedCone ℚ (ι → ℚ) := PointedCone.hull ℚ (embQ '' (s₂ : Set N))
  have hmemQ : embQ n ∈ C₂Q := by
    by_contra hnot
    have hfg : C₂Q.FG := ⟨s₂.image embQ, by simp [C₂Q, Finset.coe_image]⟩
    obtain ⟨f, hf_nonneg, hf_neg⟩ := hfg.exists_cone_dual_nonneg_and_lt_zero hnot
    obtain ⟨D, w, hD, hw⟩ := clear_denoms_fin_rat (fun j : ι => f (Pi.single j (1 : ℚ)))
    let m : N →+ ℤ := (b.constr ℤ w).toAddMonoidHom
    have hm_eval : ∀ x : N, (m x : ℚ) = (D : ℚ) * f (embQ x) := fun x => by
      have hx : embQ x = ∑ j : ι, (b.repr x j : ℚ) • Pi.single j (1 : ℚ) := by
        ext k; simp [embQ, Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum, Finset.mul_sum]
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, map_smul, smul_eq_mul,
        show m (b j) = w j by simp [m], hw j]
      simp only [Int.cast_id]; ring
    have hm_τ₂ : m ∈ dualSemigroup hi (PointedCone.hull ℝ (i '' (s₂ : Set N))) := by
      rw [mem_dualSemigroup_hull_image]
      intro a ha
      have hma : (0 : ℚ) ≤ (m a : ℚ) := hm_eval a ▸ mul_nonneg (Nat.cast_nonneg D)
        (hf_nonneg (embQ a) (PointedCone.subset_hull (Set.mem_image_of_mem embQ ha)))
      exact_mod_cast hma
    have hmn_nonneg : (0 : ℚ) ≤ (m n : ℚ) := by
      exact_mod_cast (mem_dualSemigroup_hull_image hi _ m).mp (hle hm_τ₂) n hn
    have hmn_neg : (m n : ℚ) < 0 :=
      hm_eval n ▸ mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hD) hf_neg
    linarith
  change embQ n ∈ Submodule.span {q : ℚ // 0 ≤ q} (embQ '' (s₂ : Set N)) at hmemQ
  rw [Submodule.mem_span_set'] at hmemQ
  rcases hmemQ with ⟨k, c, g, hsum⟩
  have hsum_R : i n = ∑ t : Fin k, ((c t : ℚ) : ℝ) • liftR (g t).1 := by
    rw [← hliftR_embQ n, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change liftR ((c t : ℚ) • (g t).1) = ((c t : ℚ) : ℝ) • liftR (g t).1
    simp only [liftR, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Rat.cast_mul, mul_smul, Finset.smul_sum]
  rw [hsum_R]
  refine Submodule.sum_mem _ fun t _ => ?_
  rcases (g t).2 with ⟨a, ha, hga⟩
  rw [← hga, hliftR_embQ a]
  exact PointedCone.smul_mem _ (Rat.cast_nonneg.mpr (c t).2)
    (PointedCone.subset_hull (Set.mem_image_of_mem i ha))

private theorem salient_of_dualSemigroup_span (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V}
    (hspan : ∀ m : N →+ ℤ, ∃ u ∈ dualSemigroup hi σ, ∃ v ∈ dualSemigroup hi σ, u - v = m) :
    (σ : ConvexCone ℝ V).Salient := by
  have := hi.free
  have := hi.finite
  intro x hx hx0 hnx
  have hzero : ∀ m : N →+ ℤ, hi.realCharacter m x = 0 := fun m => by
    obtain ⟨u, hu, v, hv, rfl⟩ := hspan m
    have h0 : ∀ w ∈ dualSemigroup hi σ, hi.realCharacter w x = 0 := fun w hw => by
      have h1 := (mem_dualSemigroup hi w).mp hw hx
      have h2 := (mem_dualSemigroup hi w).mp hw hnx
      rw [map_neg] at h2; linarith
    rw [map_sub, LinearMap.sub_apply, h0 u hu, h0 v hv, sub_self]
  apply hx0
  let b := Module.Free.chooseBasis ℤ N
  apply (hi.isBaseChange.basis b).repr.injective
  ext j
  simp only [map_zero, Finsupp.zero_apply]
  have h0 := hzero (b.coord j).toAddMonoidHom
  rw [hi.realCharacter_coord b j] at h0
  simpa using h0

private theorem cone_of_fg_saturated_submonoid_dual (hi : IsIntegralLattice i)
    {S : AddSubmonoid (N →+ ℤ)} (G : Finset (N →+ ℤ))
    (hG : AddSubmonoid.closure (G : Set (N →+ ℤ)) = S)
    (hsat : ∀ (m : N →+ ℤ) (d : ℕ), 0 < d → d • m ∈ S → m ∈ S) :
    ∃ (sN : Finset N), dualSemigroup hi (PointedCone.hull ℝ (i '' (sN : Set N))) = S := by
  classical
  have := hi.free
  have := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  let ι := Module.Free.ChooseBasisIndex ℤ N
  let _ : Fintype ι := Fintype.ofFinite ι
  let embQ : N →+ (ι → ℚ) :=
    { toFun := fun n j => (b.repr n j : ℚ)
      map_zero' := by ext j; simp
      map_add' := fun x y => by ext j; simp }
  let φQ : (N →+ ℤ) →+ Module.Dual ℚ (ι → ℚ) :=
    { toFun := fun m =>
        { toFun := fun v => ∑ j : ι, (m (b j) : ℚ) * v j
          map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      map_zero' := by ext v; simp
      map_add' := fun m₁ m₂ => by ext v; simp [add_mul, Finset.sum_add_distrib] }
  have hφQ_embQ : ∀ (m : N →+ ℤ) (n : N), φQ m (embQ n) = (m n : ℚ) := fun m n => by
    conv_rhs => rw [← b.sum_repr n, map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, mul_comm]; simp only [Int.cast_id]; rfl
  have hφQ_inj : Function.Injective φQ := fun m₁ m₂ heq => by
    have hbasis : ∀ j : ι, m₁ (b j) = m₂ (b j) := fun j => by
      have h := congrArg (fun f : Module.Dual ℚ (ι → ℚ) => f (Pi.single j (1 : ℚ))) heq
      simp only [φQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h
      exact_mod_cast h
    ext n
    rw [← b.sum_repr n, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, map_zsmul, hbasis j]
  let CQ : PointedCone ℚ (Module.Dual ℚ (ι → ℚ)) := PointedCone.hull ℚ (φQ '' (G : Set (N →+ ℤ)))
  have hCQ_fg : CQ.FG := ⟨G.image φQ, by simp [CQ, Finset.coe_image]⟩
  let σQ : PointedCone ℚ (ι → ℚ) :=
    PointedCone.dual (LinearMap.id : Module.Dual ℚ (ι → ℚ) →ₗ[ℚ] Module.Dual ℚ (ι → ℚ))
      (CQ : Set (Module.Dual ℚ (ι → ℚ)))
  obtain ⟨sQ, hsQ⟩ := (PointedCone.DualFG.dual_of_fg LinearMap.id hCQ_fg).fg
  change Submodule.span (Nonneg ℚ) (sQ : Set (ι → ℚ)) = σQ at hsQ
  have hclear_sQ : ∀ v : ι → ℚ, ∃ (D : ℕ) (n : N), 0 < D ∧ embQ n = (D : ℚ) • v := fun v => by
    obtain ⟨D, w', hD, hw'⟩ := clear_denoms_fin_rat v
    refine ⟨D, ∑ k : ι, w' k • b k, hD, funext fun j => ?_⟩
    have hrepr : b.repr (∑ k : ι, w' k • b k) j = w' j := by
      rw [map_sum, show (∑ k : ι, b.repr (w' k • b k)) j =
          ∑ k : ι, b.repr (w' k • b k) j from map_sum (Finsupp.applyAddHom j) _ _]
      simp [Finsupp.single_apply]
    change (b.repr (∑ k : ι, w' k • b k) j : ℚ) = (D : ℚ) * v j
    rw [hrepr, hw' j]
  let sN : Finset N := sQ.image fun v => (hclear_sQ v).choose_spec.choose
  have hσQ_eq_sN : σQ = PointedCone.hull ℚ (embQ '' (sN : Set N)) := by
    apply le_antisymm
    · rw [← hsQ, Submodule.span_le]
      intro v hv
      have hspec := (hclear_sQ v).choose_spec.choose_spec
      have hDv : ((hclear_sQ v).choose : ℚ) • v ∈ PointedCone.hull ℚ (embQ '' (sN : Set N)) :=
        hspec.2 ▸ PointedCone.subset_hull
          (Set.mem_image_of_mem embQ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
      exact (PointedCone.smul_mem_iff _ (Nat.cast_pos.mpr hspec.1)).mp hDv
    · rw [PointedCone.hull, Submodule.span_le]
      rintro _ ⟨n, hn, rfl⟩
      rcases Finset.mem_image.mp hn with ⟨v, hv, rfl⟩
      rw [(hclear_sQ v).choose_spec.choose_spec.2]
      exact PointedCone.smul_mem σQ (Nat.cast_nonneg _) (hsQ ▸ Submodule.subset_span hv)
  refine ⟨sN, le_antisymm ?_ ?_⟩
  · intro m hm
    have hφ_nonneg : ∀ v ∈ σQ, 0 ≤ φQ m v := by
      rw [hσQ_eq_sN, PointedCone.hull]
      intro v hv
      rw [Submodule.mem_span_set'] at hv
      rcases hv with ⟨k, c, g, rfl⟩
      rw [map_sum]
      refine Finset.sum_nonneg fun t _ => ?_
      rcases (g t).2 with ⟨n, hn, hgn⟩
      change 0 ≤ φQ m ((c t : ℚ) • (g t).1)
      rw [map_smul, smul_eq_mul, ← hgn, hφQ_embQ]
      have hmn_q : (0 : ℚ) ≤ (m n : ℚ) := by
        exact_mod_cast (mem_dualSemigroup_hull_image hi _ m).mp hm n hn
      exact mul_nonneg (c t).2 hmn_q
    have hφ_mem : φQ m ∈ CQ := by
      by_contra hnot
      obtain ⟨Φ, hΦ_nonneg, hΦ_neg⟩ := hCQ_fg.exists_cone_dual_nonneg_and_lt_zero hnot
      let v : ι → ℚ := (Module.evalEquiv ℚ (ι → ℚ)).symm Φ
      have hv_apply : ∀ ψ : Module.Dual ℚ (ι → ℚ), Φ ψ = ψ v := fun ψ => by
        have h := congrArg (fun F : Module.Dual ℚ (Module.Dual ℚ (ι → ℚ)) => F ψ)
          ((Module.evalEquiv ℚ (ι → ℚ)).apply_symm_apply Φ)
        exact h.symm
      have h1 := hφ_nonneg v (fun ψ hψ => by simpa [hv_apply ψ] using hΦ_nonneg ψ hψ)
      rw [← hv_apply (φQ m)] at h1; linarith
    change φQ m ∈ Submodule.span {q : ℚ // 0 ≤ q} (φQ '' (G : Set (N →+ ℤ))) at hφ_mem
    rw [Submodule.mem_span_set'] at hφ_mem
    rcases hφ_mem with ⟨k, c, g, hsum⟩
    obtain ⟨D, w_c, hD, hwc⟩ := clear_denoms_fin_rat (fun t : Fin k => (c t : ℚ))
    have hwc_nonneg : ∀ t : Fin k, 0 ≤ w_c t := fun t => by
      have h0 : (0 : ℚ) ≤ (w_c t : ℚ) := hwc t ▸ mul_nonneg (Nat.cast_nonneg D) (c t).2
      exact_mod_cast h0
    have hchoose_g : ∀ t : Fin k, ∃ m_t ∈ G, φQ m_t = (g t).1 := fun t => (g t).2
    let m_sum : N →+ ℤ := ∑ t : Fin k, (w_c t).toNat • (hchoose_g t).choose
    have hm_sum_mem : m_sum ∈ S := hG ▸ sum_mem fun t _ =>
      nsmul_mem (AddSubmonoid.subset_closure (hchoose_g t).choose_spec.1) _
    have hD_eq : D • m = m_sum := by
      apply hφQ_inj
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← hsum, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, (hchoose_g t).choose_spec.2]
      change (D : ℚ) • ((c t : ℚ) • (g t).1) = (((w_c t).toNat : ℕ) : ℚ) • (g t).1
      rw [smul_smul, ← hwc t, show (((w_c t).toNat : ℕ) : ℚ) = (w_c t : ℚ) from by
        exact_mod_cast Int.toNat_of_nonneg (hwc_nonneg t)]
    exact hsat m D hD (hD_eq ▸ hm_sum_mem)
  · rw [← hG, AddSubmonoid.closure_le]
    intro m hmG
    rw [SetLike.mem_coe, mem_dualSemigroup_hull_image]
    intro n hn
    have h0 : 0 ≤ φQ m (embQ n) :=
      (hσQ_eq_sN ▸ PointedCone.subset_hull (Set.mem_image_of_mem embQ hn))
        (PointedCone.subset_hull (Set.mem_image_of_mem φQ hmG))
    rw [hφQ_embQ] at h0; exact_mod_cast h0

private theorem cone_of_fg_saturated_submonoid (hi : IsIntegralLattice i)
    (S : AddSubmonoid (N →+ ℤ)) (hfg : S.FG)
    (hsat : ∀ (m : N →+ ℤ) (d : ℕ), 0 < d → d • m ∈ S → m ∈ S)
    (hspan : ∀ m : N →+ ℤ, ∃ u ∈ S, ∃ v ∈ S, u - v = m) :
    ∃ (σ : PointedCone ℝ V), IsToricCone i σ ∧ dualSemigroup hi σ = S := by
  classical
  obtain ⟨Sgen, hSgen, hSfin⟩ := (AddSubmonoid.fg_iff S).mp hfg
  obtain ⟨sN, hdual_eq⟩ := cone_of_fg_saturated_submonoid_dual hi hSfin.toFinset
    (by simpa using hSgen) hsat
  let σ : PointedCone ℝ V := PointedCone.hull ℝ (i '' (sN : Set N))
  exact ⟨σ, ⟨isLatticeRational_hull_image i sN,
    salient_of_dualSemigroup_span hi (hdual_eq.symm ▸ hspan)⟩, hdual_eq⟩

private theorem mapDomain_incl_coeff_eq_zero {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ) {w : dualSemigroup hi τ}
    (hw : w.1 ∉ dualSemigroup hi σ) (g : ToricRing K hi σ) :
    (AddMonoidAlgebra.mapDomainAlgHom K K
      (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le)) g).coeff w = 0 := by
  refine toricRing_induction_linear
    (P := fun x => (AddMonoidAlgebra.mapDomainAlgHom K K
      (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le)) x).coeff w = 0)
    (by simp)
    (fun x y hx hy => by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      add_zero])
    (fun u c => ?_) g
  rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (fun h => hw (congrArg Subtype.val h ▸ u.2))

/-- **Toric-subalgebra Minkowski–Weyl cone recovery**: Let $A \subseteq K[S_\tau]$ be a normal
finitely generated $\mathbb{T}$-graded subalgebra over a field $K$ such that
$K[S_\tau] = A[\chi^{-w}]$ for some character monomial $\chi^w \in A$. Using finite generation and
saturation of the weight semigroup together with Minkowski–Weyl and finite cone duality over
$\mathbb{Q}$, there exists a toric cone $\sigma$ such that:
1. `IsToricCone i σ`,
2. `τ.IsFaceOf σ`,
3. `dualSemigroup hi σ = algebraWeightSemigroup K A`, and
4. $A$ equals the image of `ToricRing K hi σ` under the canonical face inclusion into
   `ToricRing K hi τ`. -/
theorem toric_cone_of_graded_loc_subalgebra {K : Type*} [Field K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    (A : Subalgebra K (ToricRing K hi τ))
    (hft : Algebra.FiniteType K A)
    (hnorm : IsIntegrallyClosed A)
    (hgrad : ∀ f ∈ A, ∀ u : dualSemigroup hi τ, AddMonoidAlgebra.single u (f.coeff u) ∈ A)
    (hopen : ∃ (w : dualSemigroup hi τ) (hw : charMonomial K w ∈ A),
      IsLocalization.Away (⟨charMonomial K w, hw⟩ : A) (ToricRing K hi τ)) :
    ∃ (σ : PointedCone ℝ V) (_ : IsToricCone i σ) (hτ_face : τ.IsFaceOf σ),
      dualSemigroup hi σ = algebraWeightSemigroup K A ∧
      A = (AddMonoidAlgebra.mapDomainAlgHom K K
        (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ_face.le))).range := by
  classical
  obtain ⟨w, hwA, hloc⟩ := hopen
  let aw : A := ⟨charMonomial K w, hwA⟩
  have hw_neg : -w.1 ∈ dualSemigroup hi τ := by
    rcases IsLocalization.Away.algebraMap_isUnit (S := ToricRing K hi τ) aw with ⟨u_inv, hu_inv⟩
    have hmul : charMonomial K w * (u_inv⁻¹ : (ToricRing K hi τ)ˣ).1 = 1 := by
      change (algebraMap A (ToricRing K hi τ) aw) * (u_inv⁻¹ : (ToricRing K hi τ)ˣ).1 = 1
      rw [← hu_inv]; exact_mod_cast u_inv.val_inv
    have hcoeff := congrArg (fun f : ToricRing K hi τ => f.coeff 0) hmul
    rw [AddMonoidAlgebra.coeff_mul,
      show (1 : ToricRing K hi τ).coeff 0 = 1 by
        change (AddMonoidAlgebra.single (0 : dualSemigroup hi τ) (1 : K)).coeff 0 = 1
        simp [AddMonoidAlgebra.coeff_single]] at hcoeff
    by_contra hnot
    have hzero : (charMonomial K w).coeff.sum (fun a₁ b₁ =>
        ((u_inv⁻¹ : (ToricRing K hi τ)ˣ).1).coeff.sum fun a₂ b₂ =>
          if a₁ + a₂ = 0 then b₁ * b₂ else 0) = 0 := by
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun a₁ ha₁ => ?_
      have ha₁w : a₁ = w := by
        rw [charMonomial_def, AddMonoidAlgebra.coeff_single] at ha₁
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset ha₁)
      subst a₁
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      split_ifs with h0
      · exfalso
        have hneg_eq : a₂.1 = -w.1 := by
          ext n
          have h := congrArg (fun u : dualSemigroup hi τ => u.1 n) h0
          simp only [AddSubmonoid.coe_add, AddMonoidHom.add_apply, ZeroMemClass.coe_zero,
            AddMonoidHom.zero_apply] at h
          change a₂.1 n = -w.1 n; omega
        exact hnot (hneg_eq ▸ a₂.2)
      · rfl
    exact zero_ne_one (hzero.symm.trans hcoeff)
  have hclear : ∀ u : dualSemigroup hi τ, ∃ d : ℕ, u.1 + d • w.1 ∈ algebraWeightSemigroup K A := by
    intro u
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers aw) (charMonomial K u)
    rcases s.2 with ⟨d, hd⟩
    refine ⟨d, add_mem u.2 (nsmul_mem w.2 d), ?_⟩
    have hval : charMonomial K u * (charMonomial K w) ^ d = a.1 := by
      simpa [show algebraMap A (ToricRing K hi τ) s.1 = (charMonomial K w) ^ d by rw [← hd]; rfl]
        using hs
    have hmon : charMonomial K ⟨u.1 + d • w.1, add_mem u.2 (nsmul_mem w.2 d)⟩ = a.1 := by
      rw [← hval, ← charMonomial_nsmul, ← charMonomial_add]; rfl
    exact hmon ▸ a.2
  have hspan : ∀ m : N →+ ℤ, ∃ u v : dualSemigroup hi τ,
      charMonomial K u ∈ A ∧ charMonomial K v ∈ A ∧ u.1 - v.1 = m := by
    intro m
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hτ.exists_mem_dualSemigroup_sub_eq hi m
    obtain ⟨d₁, h₁⟩ := hclear ⟨m₁, hm₁⟩
    obtain ⟨d₂, h₂⟩ := hclear ⟨m₂, hm₂⟩
    have hraise : ∀ {x : N →+ ℤ} {d₀ d : ℕ}, d₀ ≤ d →
        x + d₀ • w.1 ∈ algebraWeightSemigroup K A → x + d • w.1 ∈ algebraWeightSemigroup K A := by
      intro x d₀ d hle hx
      have heq : x + d • w.1 = (x + d₀ • w.1) + (d - d₀) • w.1 := by
        ext n
        simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
        have : (d : ℤ) = (d₀ : ℤ) + ((d - d₀ : ℕ) : ℤ) := by omega
        rw [this]; ring
      exact heq ▸ add_mem hx
        (nsmul_mem (show w.1 ∈ algebraWeightSemigroup K A from ⟨w.2, hwA⟩) (d - d₀))
    let d := max d₁ d₂
    obtain ⟨hu_τ, huA'⟩ := hraise (le_max_left d₁ d₂) h₁
    obtain ⟨hv_τ, hvA'⟩ := hraise (le_max_right d₁ d₂) h₂
    exact ⟨⟨m₁ + d • w.1, hu_τ⟩, ⟨m₂ + d • w.1, hv_τ⟩, huA', hvA', by ext n; simp⟩
  obtain ⟨σ, hσ, hdual_eq⟩ := cone_of_fg_saturated_submonoid hi (algebraWeightSemigroup K A)
    (fg_algebraWeightSemigroup hft hgrad)
    (fun m d hd hdm => saturated_algebraWeightSemigroup hnorm hspan hd hdm)
    (fun m => by
      obtain ⟨u, v, huA, hvA, huv⟩ := hspan m
      exact ⟨u.1, ⟨u.2, huA⟩, v.1, ⟨v.2, hvA⟩, huv⟩)
  have hw_σ : w.1 ∈ dualSemigroup hi σ := hdual_eq.symm ▸ ⟨w.2, hwA⟩
  let F : PointedCone ℝ V := σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter w.1))
  have hF_face : F.IsFaceOf σ :=
    PointedCone.isFaceOf_inf_ker fun x hx => (mem_dualSemigroup hi w.1).mp hw_σ hx
  have hF_rat : IsLatticeRational i F := hσ.rational.of_isFaceOf hF_face
  have hF_dual : dualSemigroup hi F = dualSemigroup hi τ := by
    rw [dualSemigroup_inf_ker_eq_sup hi hσ.fg hw_σ, hdual_eq]
    apply le_antisymm
    · exact sup_le (fun m ⟨hm_τ, _⟩ => hm_τ)
        (AddSubmonoid.closure_le.mpr (Set.singleton_subset_iff.mpr hw_neg))
    · intro u hu
      obtain ⟨d, hd_mem⟩ := hclear ⟨u, hu⟩
      have heq : u = (u + d • w.1) + d • (-w.1) := by
        ext n; simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.neg_apply,
          nsmul_eq_mul]; ring
      exact heq ▸ add_mem (AddSubmonoid.mem_sup_left hd_mem)
        (AddSubmonoid.mem_sup_right
          (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_singleton _)) d))
  have hτ_eq_F : τ = F := le_antisymm
    (dualSemigroup_le_imp_cone_le hi hτ.rational hF_rat hF_dual.le)
    (dualSemigroup_le_imp_cone_le hi hF_rat hτ.rational hF_dual.symm.le)
  have hτ_face : τ.IsFaceOf σ := hτ_eq_F ▸ hF_face
  refine ⟨σ, hσ, hτ_face, hdual_eq, ?_⟩
  ext f
  rw [mem_subalgebra_iff_support_weight hgrad f]
  constructor
  · intro hsupp
    refine ⟨∑ u ∈ f.coeff.support.attach, (f.coeff u.1) •
        charMonomial K ⟨u.1.1, hdual_eq.symm ▸ hsupp u.1 u.2⟩, ?_⟩
    change (AddMonoidAlgebra.mapDomainAlgHom K K
      (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ_face.le))) _ = f
    rw [map_sum]
    conv_rhs => rw [toricRing_eq_sum_support f, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, charMonomial_def, charMonomial_def, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  · rintro ⟨g, rfl⟩ u hu
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hu
      (mapDomain_incl_coeff_eq_zero hτ_face (hdual_eq.symm ▸ hnot) g)

end ToricConeRecovery

section RootComulClosure

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The left $\mathbb{G}_a$-derivation $\delta_\rho = \frac{d}{d\pmb{\alpha}_\rho}$ on
$K[S_\tau]$ of degree $-a_\rho$ (Section 5, proof of Theorem 5.5). -/
noncomputable def leftRootDerivation (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b) (ρ : ToricRay τ) :
    Derivation K (ToricRing K hi τ) (ToricRing K hi τ) :=
  demazureDerivation K hτ (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)
    ((compatibleRootFamily_of_dualPair hτ ha hb).isDemazureRoot_fst ρ)

/-- The right $\mathbb{G}_a$-derivation $\partial_\rho = \frac{d}{d\pmb{\beta}_\rho}$ on
$K[S_\tau]$ of degree $-b_\rho$ (Section 5, proof of Theorem 5.5). -/
noncomputable def rightRootDerivation (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b) (ρ : ToricRay τ) :
    Derivation K (ToricRing K hi τ) (ToricRing K hi τ) :=
  demazureDerivation K hτ (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)
    ((compatibleRootFamily_of_dualPair hτ ha hb).isDemazureRoot_snd ρ)

private noncomputable def tensorCoeffFunctional (K : Type*) [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (w₁ w₂ : dualSemigroup hi τ) :
    (ToricRing K hi τ ⊗[K] ToricRing K hi τ) →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun g => f.coeff w₁ * g.coeff w₂
          map_add' := fun g₁ g₂ => by simp [mul_add]
          map_smul' := fun c g => by simp [mul_left_comm] }
      map_add' := fun f₁ f₂ => by ext g; simp [add_mul]
      map_smul' := fun c f => by ext g; simp [mul_assoc] }

@[simp]
private theorem tensorCoeffFunctional_tmul {K : Type*} [CommRing K] {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (w₁ w₂ : dualSemigroup hi τ) (f g : ToricRing K hi τ) :
    tensorCoeffFunctional K w₁ w₂ (f ⊗ₜ[K] g) = f.coeff w₁ * g.coeff w₂ := by
  rfl

private theorem tensorCoeffFunctional_map_eq_zero {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} (hτ : τ.IsFaceOf σ)
    {w₁ w₂ : dualSemigroup hi τ}
    (hnot : w₁.1 ∉ dualSemigroup hi σ ∨ w₂.1 ∉ dualSemigroup hi σ)
    (z : ToricRing K hi σ ⊗[K] ToricRing K hi σ) :
    let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
      AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le))
    tensorCoeffFunctional K w₁ w₂ (Algebra.TensorProduct.map incl incl z) = 0 := by
  intro incl
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    simp only [Algebra.TensorProduct.map_tmul, tensorCoeffFunctional_tmul]
    rcases hnot with h1 | h2
    · rw [mapDomain_incl_coeff_eq_zero hτ h1 f, zero_mul]
    · rw [mapDomain_incl_coeff_eq_zero hτ h2 g, mul_zero]
  | add x y hx hy => simp [map_add, hx, hy]

private theorem rootShiftFstCompl_refl_injective {hi : IsIntegralLattice i}
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)
    (u : dualSemigroup hi τ) {c₁ c₂ : ToricRay τ → ℕ}
    (hc₁ : c₁ ∈ rootIndexBox hi hτ (PointedCone.IsFaceOf.refl τ) u)
    (hc₂ : c₂ ∈ rootIndexBox hi hτ (PointedCone.IsFaceOf.refl τ) u)
    (heq : rootShiftFstCompl (compatibleRootFamily_of_dualPair hτ ha hb) u c₁ =
      rootShiftFstCompl (compatibleRootFamily_of_dualPair hτ ha hb) u c₂) :
    c₁ = c₂ := by
  classical
  let hcomp := compatibleRootFamily_of_dualPair hτ ha hb
  have hpair : ∀ c ∈ rootIndexBox hi hτ (PointedCone.IsFaceOf.refl τ) u, ∀ ρ : ToricRay τ,
      (rootShiftFstCompl hcomp u c).1 (primitiveGenerator hi hτ ρ) = (c ρ : ℤ) := by
    intro c hc ρ
    rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply]
    change u.1 (primitiveGenerator hi hτ ρ) +
      (AddMonoidHom.eval (primitiveGenerator hi hτ ρ))
        (∑ r : ToricRay τ, ((u.1 (primitiveGenerator hi hτ r)).toNat - c r) • -(a r).1) = (c ρ : ℤ)
    rw [map_sum, Finset.sum_eq_single ρ]
    · have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ
      have hle := mem_rootIndexBox_iff.mp hc ρ
      change u.1 (primitiveGenerator hi hτ ρ) +
        (((u.1 (primitiveGenerator hi hτ ρ)).toNat - c ρ) • -(a ρ).1)
          (primitiveGenerator hi hτ ρ) = (c ρ : ℤ)
      simp only [AddMonoidHom.smul_apply, nsmul_eq_mul, AddMonoidHom.neg_apply,
        (isDualRaySection_iff.mp ha).1 ρ]
      omega
    · intro r _ hne
      change (((u.1 (primitiveGenerator hi hτ r)).toNat - c r) • -(a r).1)
        (primitiveGenerator hi hτ ρ) = 0
      simp [(isDualRaySection_iff.mp ha).2 r ρ (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ ρ) h
  ext ρ
  have h1 := hpair c₁ hc₁ ρ
  rw [heq] at h1
  exact_mod_cast h1.symm.trans (hpair c₂ hc₂ ρ)

/-- **Key Demazure-root step of Theorem 5.5**: If the group comultiplication
`semidirectComulAlgHom K hτ ha hb` on $K[S_\tau]$ restricts to a sub-bialgebra structure on
$K[S_\sigma]$ (over a field $K$ of characteristic zero), then $e_1^{(\rho)} = -a_\rho$ and
$e_2^{(\rho)} = -b_\rho$ form a compatible family of Demazure roots of $\sigma$ with respect to
the face $\tau$, and $K[S_\sigma]$ is invariant under both derivations $\delta_\rho$ and
$\partial_\rho$. -/
theorem isCompatibleRootFamily_of_comul_closed {K : Type*} [Field K] [CharZero K]
    {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi (hσ.of_isFaceOf hτ) a)
    (hb : IsDualRaySection hi (hσ.of_isFaceOf hτ) b)
    (hclosed : ∀ u : dualSemigroup hi σ,
      let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
        AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le))
      semidirectComulAlgHom K (hσ.of_isFaceOf hτ) ha hb (incl (charMonomial K u)) ∈
        (Algebra.TensorProduct.map incl incl).range) :
    IsCompatibleRootFamily hi hσ hτ (fun ρ => -(a ρ).1) (fun ρ => -(b ρ).1) := by
  classical
  let hτc := hσ.of_isFaceOf hτ
  let hcompτ := compatibleRootFamily_of_dualPair hτc ha hb
  let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
    AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le))
  have hshift_mem : ∀ (u : dualSemigroup hi σ) (ρ : ToricRay τ),
      1 ≤ u.1 (primitiveGenerator hi hτc ρ) →
      u.1 + (-(a ρ).1) ∈ dualSemigroup hi σ ∧ u.1 + (-(b ρ).1) ∈ dualSemigroup hi σ := by
    intro u ρ hpos
    let uτ : dualSemigroup hi τ := ⟨u.1, dualSemigroup_anti hi hτ.le u.2⟩
    have hincl_u : incl (charMonomial K u) = charMonomial K uτ := by
      simp [incl, charMonomial_def, uτ]; rfl
    obtain ⟨z, hz⟩ := hclosed u
    rw [hincl_u, prop_3_2_comult hτc ha hb uτ, rootComulLinear_charMonomial] at hz
    change Algebra.TensorProduct.map incl incl z = _ at hz
    let d : ToricRay τ → ℕ := fun r => (u.1 (primitiveGenerator hi hτc r)).toNat
    have hdρ : 1 ≤ d ρ := by dsimp only [d]; omega
    have hcoeff_single : ∀ c₀ ∈ rootIndexBox hi hτc (PointedCone.IsFaceOf.refl τ) uτ,
        (rootBinomCoeff hi hτc (PointedCone.IsFaceOf.refl τ) uτ c₀ : K) ≠ 0 →
        (rootShiftSnd hcompτ uτ c₀).1 ∈ dualSemigroup hi σ ∧
          (rootShiftFstCompl hcompτ uτ c₀).1 ∈ dualSemigroup hi σ := by
      intro c₀ hc₀ hbin
      have heval : tensorCoeffFunctional K (rootShiftSnd hcompτ uτ c₀)
          (rootShiftFstCompl hcompτ uτ c₀) (Algebra.TensorProduct.map incl incl z) =
          (rootBinomCoeff hi hτc (PointedCone.IsFaceOf.refl τ) uτ c₀ : K) := by
        rw [hz, map_sum, Finset.sum_eq_single c₀]
        · rw [map_smul, tensorCoeffFunctional_tmul]; simp [charMonomial_def]
        · intro c hc hne
          rw [map_smul, tensorCoeffFunctional_tmul]
          have hne_snd : rootShiftFstCompl hcompτ uτ c ≠ rootShiftFstCompl hcompτ uτ c₀ :=
            fun heq => hne (rootShiftFstCompl_refl_injective hτc ha hb uτ hc hc₀ heq)
          have h0 : (charMonomial K (rootShiftFstCompl hcompτ uτ c)).coeff
              (rootShiftFstCompl hcompτ uτ c₀) = 0 := by
            rw [charMonomial_def, AddMonoidAlgebra.coeff_single]
            exact Finsupp.single_eq_of_ne hne_snd.symm
          rw [h0, mul_zero, smul_zero]
        · intro h; exact absurd hc₀ h
      by_contra hnot
      rw [not_and_or] at hnot
      exact hbin (heval.symm.trans (tensorCoeffFunctional_map_eq_zero hτ hnot z))
    let c₁ : ToricRay τ → ℕ := fun r => if r = ρ then d ρ - 1 else d r
    have hc₁ : c₁ ∈ rootIndexBox hi hτc (PointedCone.IsFaceOf.refl τ) uτ :=
      mem_rootIndexBox_iff.mpr fun r => by
        change c₁ r ≤ d r; dsimp only [c₁]; split_ifs with h
        · subst h; omega
        · omega
    have hbin₁ : (rootBinomCoeff hi hτc (PointedCone.IsFaceOf.refl τ) uτ c₁ : K) ≠ 0 := by
      rw [rootBinomCoeff_def]
      have hprod : (∏ r : ToricRay τ, Nat.choose (d r) (c₁ r)) = d ρ := by
        rw [Finset.prod_eq_single ρ]
        · simp only [c₁, ↓reduceIte]
          rw [← Nat.choose_symm (Nat.sub_le (d ρ) 1), Nat.sub_sub_self hdρ, Nat.choose_one_right]
        · intro r _ hr; simp [c₁, hr]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      change ((∏ r : ToricRay τ, Nat.choose (d r) (c₁ r) : ℕ) : K) ≠ 0
      rw [hprod]; exact Nat.cast_ne_zero.mpr (by omega)
    have hfst₁ : (rootShiftFstCompl hcompτ uτ c₁).1 = u.1 + (-(a ρ).1) := by
      rw [rootShiftFstCompl_coe hcompτ hc₁]
      congr 1
      rw [Finset.sum_eq_single ρ]
      · have hsub : (uτ.1 (primitiveGenerator hi hτc ρ)).toNat - c₁ ρ = 1 := by
          change d ρ - (if ρ = ρ then d ρ - 1 else d ρ) = 1; simp only [↓reduceIte]; omega
        rw [hsub, one_nsmul]
      · intro r _ hr
        have hsub : (uτ.1 (primitiveGenerator hi hτc r)).toNat - c₁ r = 0 := by
          change d r - (if r = ρ then d ρ - 1 else d r) = 0; simp [hr]
        rw [hsub, zero_nsmul]
      · intro h; exact absurd (Finset.mem_univ ρ) h
    let c₂ : ToricRay τ → ℕ := fun r => if r = ρ then 1 else 0
    have hc₂ : c₂ ∈ rootIndexBox hi hτc (PointedCone.IsFaceOf.refl τ) uτ :=
      mem_rootIndexBox_iff.mpr fun r => by
        change c₂ r ≤ d r; dsimp only [c₂]; split_ifs with h
        · subst h; omega
        · omega
    have hbin₂ : (rootBinomCoeff hi hτc (PointedCone.IsFaceOf.refl τ) uτ c₂ : K) ≠ 0 := by
      rw [rootBinomCoeff_def]
      have hprod : (∏ r : ToricRay τ, Nat.choose (d r) (c₂ r)) = d ρ := by
        rw [Finset.prod_eq_single ρ]
        · simp [c₂]
        · intro r _ hr; simp [c₂, hr]
        · intro h; exact absurd (Finset.mem_univ ρ) h
      change ((∏ r : ToricRay τ, Nat.choose (d r) (c₂ r) : ℕ) : K) ≠ 0
      rw [hprod]; exact Nat.cast_ne_zero.mpr (by omega)
    have hsnd₂ : (rootShiftSnd hcompτ uτ c₂).1 = u.1 + (-(b ρ).1) := by
      rw [rootShiftSnd_coe hcompτ hc₂]
      congr 1
      change ∑ r ∈ Finset.univ, c₂ r • (-(b r).1) = -(b ρ).1
      rw [Finset.sum_eq_single ρ]
      · simp [c₂]
      · intro r _ hr; simp [c₂, hr]
      · intro h; exact absurd (Finset.mem_univ ρ) h
    exact ⟨hfst₁ ▸ (hcoeff_single c₁ hc₁ hbin₁).2, hsnd₂ ▸ (hcoeff_single c₂ hc₂ hbin₂).1⟩
  have hray_pos : ∀ (ρ : ToricRay τ) (q : ToricRay σ), q ≠ ToricRay.faceEmbedding hτ ρ →
      ∃ u : dualSemigroup hi σ,
        u.1 (primitiveGenerator hi hσ q) = 0 ∧ 1 ≤ u.1 (primitiveGenerator hi hτc ρ) := by
    intro ρ q hne
    obtain ⟨m, hm_σ, hm_ker⟩ :=
      IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hi hσ.rational q.1.2
    change σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)) = q.toPointedCone
      at hm_ker
    have hmq : m (primitiveGenerator hi hσ q) = 0 := by
      have hq_mem : i (primitiveGenerator hi hσ q) ∈ q.toPointedCone :=
        primitiveGenerator_mem hi hσ q
      rw [← hm_ker] at hq_mem
      have h0 : hi.realCharacter m (i (primitiveGenerator hi hσ q)) = 0 := hq_mem.2
      rw [hi.realCharacter_apply] at h0; exact_mod_cast h0
    have hmρ : 1 ≤ m (primitiveGenerator hi hτc ρ) := by
      have h0 : 0 ≤ m (primitiveGenerator hi hτc ρ) := by
        rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
        exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ m).mp hm_σ _
      by_contra hlt
      have hmz : m (primitiveGenerator hi hτc ρ) = 0 := by omega
      have hmem_q : i (primitiveGenerator hi hσ (ToricRay.faceEmbedding hτ ρ)) ∈
          q.toPointedCone := by
        rw [← hm_ker]
        refine ⟨(ToricRay.faceEmbedding hτ ρ).1.2.le (primitiveGenerator_mem hi hσ _), ?_⟩
        rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]
        simp [LinearMap.mem_ker, hi.realCharacter_apply, hmz]
      have hρ_sal : ((ToricRay.faceEmbedding hτ ρ).toPointedCone : ConvexCone ℝ V).Salient :=
        fun x hx hx0 hnx => hσ.salient x ((ToricRay.faceEmbedding hτ ρ).1.2.le hx) hx0
          ((ToricRay.faceEmbedding hτ ρ).1.2.le hnx)
      have hq_sal : (q.toPointedCone : ConvexCone ℝ V).Salient :=
        fun x hx hx0 hnx => hσ.salient x (q.1.2.le hx) hx0 (q.1.2.le hnx)
      have hne0 : i (primitiveGenerator hi hσ (ToricRay.faceEmbedding hτ ρ)) ≠ 0 := fun h =>
        primitiveGenerator_ne_zero hi hσ (ToricRay.faceEmbedding hτ ρ)
          (hi.injective (h.trans (map_zero i).symm))
      have hle : (ToricRay.faceEmbedding hτ ρ).toPointedCone ≤ q.toPointedCone := by
        rw [ToricRay.eq_hull_singleton _ hρ_sal (primitiveGenerator_mem hi hσ _) hne0,
          PointedCone.hull, Submodule.span_le]
        rintro _ rfl; exact hmem_q
      have hge : q.toPointedCone ≤ (ToricRay.faceEmbedding hτ ρ).toPointedCone := by
        rw [ToricRay.eq_hull_singleton q hq_sal hmem_q hne0, PointedCone.hull, Submodule.span_le]
        rintro _ rfl; exact primitiveGenerator_mem hi hσ _
      exact hne (ToricRay.toPointedCone_injective (le_antisymm hge hle))
    exact ⟨⟨m, hm_σ⟩, hmq, hmρ⟩
  refine
    { isDemazureRoot_fst := fun ρ => (isDemazureRoot_iff hi hσ _ _).mpr
        ⟨by
          rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]
          simp [(isDualRaySection_iff.mp ha).1 ρ],
          fun q hq => by
            obtain ⟨u, huq, huρ⟩ := hray_pos ρ q hq
            have h := (mem_dualSemigroup_iff_primitiveGenerator hi hσ _).mp (hshift_mem u ρ huρ).1 q
            rwa [AddMonoidHom.add_apply, huq, zero_add] at h⟩
      isDemazureRoot_snd := fun ρ => (isDemazureRoot_iff hi hσ _ _).mpr
        ⟨by
          rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]
          simp [(isDualRaySection_iff.mp hb).1 ρ],
          fun q hq => by
            obtain ⟨u, huq, huρ⟩ := hray_pos ρ q hq
            have h := (mem_dualSemigroup_iff_primitiveGenerator hi hσ _).mp (hshift_mem u ρ huρ).2 q
            rwa [AddMonoidHom.add_apply, huq, zero_add] at h⟩
      pairing_fst_ne := fun ρ ρ' hne => by simp [(isDualRaySection_iff.mp ha).2 ρ ρ' hne]
      pairing_snd_ne := fun ρ ρ' hne => by simp [(isDualRaySection_iff.mp hb).2 ρ ρ' hne] }

/-- Under the hypotheses of `isCompatibleRootFamily_of_comul_closed`, the image of $K[S_\sigma]$
in $K[S_\tau]$ is invariant under both homogeneous locally nilpotent derivations
$\delta_\rho = d/d\pmb{\alpha}_\rho$ and $\partial_\rho = d/d\pmb{\beta}_\rho$
(Section 5, proof of Theorem 5.5). -/
theorem toricRing_invariant_under_rootDerivations {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi (hσ.of_isFaceOf hτ) a)
    (hb : IsDualRaySection hi (hσ.of_isFaceOf hτ) b)
    (hcomp : IsCompatibleRootFamily hi hσ hτ (fun ρ => -(a ρ).1) (fun ρ => -(b ρ).1))
    (ρ : ToricRay τ) (f : ToricRing K hi σ) :
    let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
      AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le))
    leftRootDerivation K (hσ.of_isFaceOf hτ) ha hb ρ (incl f) ∈ incl.range ∧
      rightRootDerivation K (hσ.of_isFaceOf hτ) ha hb ρ (incl f) ∈ incl.range := by
  intro incl
  have hface_id : ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ = ρ :=
    ToricRay.toPointedCone_injective
      (ToricRay.toPointedCone_faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)
  have hinv : ∀ (e : N →+ ℤ)
      (heσ : IsDemazureRoot hi hσ (ToricRay.faceEmbedding hτ ρ) e)
      (heτ : IsDemazureRoot hi (hσ.of_isFaceOf hτ)
        (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ) e),
      demazureDerivation K (hσ.of_isFaceOf hτ)
        (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ) heτ (incl f) ∈ incl.range := by
    intro e heσ heτ
    refine toricRing_induction_linear
      (P := fun x => demazureDerivation K (hσ.of_isFaceOf hτ)
        (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ) heτ (incl x) ∈ incl.range)
      (by simp) (fun x y hx hy => by rw [map_add, map_add]; exact add_mem hx hy)
      (fun u c => ?_) f
    have hsm : AddMonoidAlgebra.single u c = c • charMonomial K u := by
      simp [charMonomial_def, AddMonoidAlgebra.smul_single]
    rw [hsm, map_smul, Derivation.map_smul]
    refine Subalgebra.smul_mem _ ?_ c
    let uτ : dualSemigroup hi τ := ⟨u.1, dualSemigroup_anti hi hτ.le u.2⟩
    have hincl_u : incl (charMonomial K u) = charMonomial K uτ := by
      simp [incl, charMonomial_def, uτ]; rfl
    rw [hincl_u]
    have hu0 : 0 ≤ uτ.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ)
        (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)) :=
      (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) uτ.1).mp uτ.2 _
    by_cases hpos : 1 ≤ uτ.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ)
        (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ))
    · rw [demazureDerivation_charMonomial_of_pos _ _ _ uτ hpos]
      have hpos' : (1 : ℤ) ≤ u.1 (primitiveGenerator hi hσ (ToricRay.faceEmbedding hτ ρ)) := by
        rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ, ← hface_id]; exact hpos
      let v : dualSemigroup hi σ := demazureShift heσ u 1
      refine ⟨(uτ.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ)
        (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)) : K) • charMonomial K v, ?_⟩
      change incl _ = _
      rw [map_smul]
      congr 1
      simp only [incl, charMonomial_def, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      apply congrArg (AddMonoidAlgebra.single · (1 : K))
      apply Subtype.ext; ext n
      change (demazureShift heσ u 1).1 n = (demazureShift heτ uτ 1).1 n
      rw [demazureShift_coe heσ u hpos', demazureShift_coe heτ uτ hpos]
    · have hz : uτ.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ)
          (ToricRay.faceEmbedding (PointedCone.IsFaceOf.refl τ) ρ)) = 0 := by omega
      rw [demazureDerivation_charMonomial_of_zero _ _ _ uτ hz]
      exact zero_mem _
  exact ⟨hinv _ (hcomp.isDemazureRoot_fst ρ) _, hinv _ (hcomp.isDemazureRoot_snd ρ) _⟩

/-- Compatibility of the root monoid comultiplication `rootComulAlgHom` on $K[S_\sigma]$ with
the group comultiplication `semidirectComulAlgHom` on $K[S_\tau]$ (Eq. `\eqref{form}`). -/
theorem rootComulAlgHom_eq_semidirectComulAlgHom {K : Type*} [CommRing K]
    {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) [Fintype (ToricRay τ)]
    {a b : ToricRay τ → dualSemigroup hi τ}
    (ha : IsDualRaySection hi (hσ.of_isFaceOf hτ) a)
    (hb : IsDualRaySection hi (hσ.of_isFaceOf hτ) b)
    (hcomp : IsCompatibleRootFamily hi hσ hτ (fun ρ => -(a ρ).1) (fun ρ => -(b ρ).1)) :
    let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
      AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ.le))
    (Algebra.TensorProduct.map incl incl).comp (rootComulAlgHom K hcomp) =
      (semidirectComulAlgHom K (hσ.of_isFaceOf hτ) ha hb).comp incl := by
  intro incl
  apply toricRing_algHom_ext
  intro u
  let hτc := hσ.of_isFaceOf hτ
  let uτ : dualSemigroup hi τ := ⟨u.1, dualSemigroup_anti hi hτ.le u.2⟩
  have hincl : ∀ w : dualSemigroup hi σ,
      incl (charMonomial K w) = charMonomial K ⟨w.1, dualSemigroup_anti hi hτ.le w.2⟩ := fun w => by
    simp [incl, charMonomial_def]; rfl
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hincl u, prop_3_2_comult hτc ha hb uτ,
    rootComulLinear_charMonomial, rootComulAlgHom_charMonomial, map_sum]
  have hbox : rootIndexBox hi hσ hτ u =
      rootIndexBox hi hτc (PointedCone.IsFaceOf.refl τ) uτ := by
    ext c; simp [mem_rootIndexBox_iff, uτ]
  rw [hbox]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcσ : c ∈ rootIndexBox hi hσ hτ u := hbox.symm ▸ hc
  rw [map_smul, Algebra.TensorProduct.map_tmul, hincl, hincl]
  have hbin : rootBinomCoeff hi hσ hτ u c =
      rootBinomCoeff hi hτc (PointedCone.IsFaceOf.refl τ) uτ c := by
    simp [rootBinomCoeff_def, uτ]
  have hsnd : (⟨(rootShiftSnd hcomp u c).1,
        dualSemigroup_anti hi hτ.le (rootShiftSnd hcomp u c).2⟩ : dualSemigroup hi τ) =
      rootShiftSnd (compatibleRootFamily_of_dualPair hτc ha hb) uτ c := by
    ext n
    rw [rootShiftSnd_coe hcomp hcσ,
      rootShiftSnd_coe (compatibleRootFamily_of_dualPair hτc ha hb) hc]
  have hfst : (⟨(rootShiftFstCompl hcomp u c).1,
        dualSemigroup_anti hi hτ.le (rootShiftFstCompl hcomp u c).2⟩ : dualSemigroup hi τ) =
      rootShiftFstCompl (compatibleRootFamily_of_dualPair hτc ha hb) uτ c := by
    ext n
    rw [rootShiftFstCompl_coe hcomp hcσ,
      rootShiftFstCompl_coe (compatibleRootFamily_of_dualPair hτc ha hb) hc]
  rw [hbin, hsnd, hfst]

end RootComulClosure

end Papers.arxiv_2510_16638

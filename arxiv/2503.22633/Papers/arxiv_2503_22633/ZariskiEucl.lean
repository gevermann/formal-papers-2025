module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic

import Papers.arxiv_2503_22633.PrincipalOpenClosure
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic

/-!
# Zariski-to-Euclidean Closure Helper over `ℂ`

This module proves (`mem_closure_of_mem_zeroLocus_ker` and its fractional generalization) that if a
point `p : Fin D → ℂ` lies in the Zariski closure of the image of a polynomial or rational map
`Φ : D(q) ⊆ (Fin N → ℂ) → (Fin D → ℂ)` defined on a non-empty principal open set `D(q)` (`q ≠ 0`),
then `p` lies in the Euclidean closure of `Φ '' D(q)`.
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology

section AlgebraicHelpers

open MvPolynomial

/-- For an injective `ℂ`-algebra map `ι : B →ₐ[ℂ] A` between integral domains where `A` is
generated over `ℂ` by finitely many elements `gensA`, there exists a nonzero `d ∈ B`, `s : ℕ`,
and an injective `ℂ`-algebra embedding `MvPolynomial (Fin s) B_d →ₐ[ℂ] A_{ι d}` making
`A_{ι d}` integral over its image. -/
private theorem exists_principal_open_algHom_integral {M : ℕ}
    {B A : Type} [CommRing B] [CommRing A] [IsDomain B] [IsDomain A]
    [Algebra ℂ B] [Algebra ℂ A] (ι : B →ₐ[ℂ] A) (hι_inj : Function.Injective ι)
    (gensA : Fin M → A) (hgens : Algebra.adjoin ℂ (Set.range gensA) = ⊤) :
    ∃ (d : nonZeroDivisors B) (s : ℕ)
      (g_h : MvPolynomial (Fin s) (Localization.Away (d : B)) →ₐ[ℂ]
        Localization.Away (ι (d : B))),
      Function.Injective g_h ∧
      (∀ b : B, g_h (MvPolynomial.C (algebraMap B (Localization.Away (d : B)) b)) =
        algebraMap A (Localization.Away (ι (d : B))) (ι b)) ∧
      Algebra.IsIntegral g_h.range (Localization.Away (ι (d : B))) := by
  let K := FractionRing B
  let S : Submonoid A := Submonoid.map ι.toMonoidHom (nonZeroDivisors B)
  have hS_nzd : S ≤ nonZeroDivisors A := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hb (hι_inj (h0.trans (map_zero _).symm))
  let A_K := Localization S
  have hA_AK_inj : Function.Injective (algebraMap A A_K) :=
    IsLocalization.injective A_K hS_nzd
  have : Nontrivial A_K := hA_AK_inj.nontrivial
  let hk_units : ∀ b : nonZeroDivisors B,
      IsUnit (((algebraMap A A_K).comp ι.toRingHom) (b : B)) :=
    fun b => IsLocalization.map_units (M := S) A_K ⟨ι (b : B), ⟨(b : B), b.prop, rfl⟩⟩
  let k_to_ak : K →+* A_K := IsLocalization.lift (M := nonZeroDivisors B) (S := K) hk_units
  have hK_AK_inj : Function.Injective k_to_ak := RingHom.injective k_to_ak
  let : Algebra K A_K := k_to_ak.toAlgebra
  have : IsScalarTower ℂ K A_K := IsScalarTower.of_algebraMap_eq fun c => by
    have h1 : algebraMap ℂ A_K c = algebraMap A A_K (ι (algebraMap ℂ B c)) := by
      rw [IsScalarTower.algebraMap_apply ℂ A A_K, ι.commutes]
    have h2 : algebraMap K A_K (algebraMap ℂ K c) =
        k_to_ak (algebraMap B K (algebraMap ℂ B c)) := by
      change k_to_ak (algebraMap ℂ K c) = _
      rw [IsScalarTower.algebraMap_apply ℂ B K]
    rw [h1, h2, IsLocalization.lift_eq hk_units (algebraMap ℂ B c)]
    rfl
  have : Algebra.FiniteType K A_K := by
    classical
    let gen : Fin M → A_K := fun i => algebraMap A A_K (gensA i)
    have h_all_mem : ∀ a : A,
      algebraMap A A_K a ∈ Algebra.adjoin K (Finset.univ.image gen : Set A_K) := by
      intro a
      have ha_adjoin : a ∈ Algebra.adjoin ℂ (Set.range gensA) := by rw [hgens]; trivial
      induction ha_adjoin using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem gen (Finset.mem_univ i)))
      | algebraMap c =>
        have hc : algebraMap A A_K (algebraMap ℂ A c) = algebraMap K A_K (algebraMap ℂ K c) := by
          rw [← IsScalarTower.algebraMap_apply ℂ A A_K, ← IsScalarTower.algebraMap_apply ℂ K A_K]
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [map_add]; exact Subalgebra.add_mem _ hy₁ hy₂
      | mul y₁ y₂ _ _ hy₁ hy₂ => rw [map_mul]; exact Subalgebra.mul_mem _ hy₁ hy₂
    refine ⟨⟨Finset.univ.image gen, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    rcases IsLocalization.mk'_surjective S x with ⟨⟨a, s_elem⟩, hax⟩
    dsimp only at hax
    rcases s_elem with ⟨s_val, b, hb, hsb⟩
    let sb : S := ⟨ι b, ⟨b, hb, rfl⟩⟩
    have hmk_sub : x = IsLocalization.mk' (M := S) A_K a sb := by
      rw [← hax]
      exact congrArg (IsLocalization.mk' (M := S) A_K a) (Subtype.ext hsb.symm)
    rw [hmk_sub]
    have hinv_unit : IsLocalization.mk' (M := S) A_K (1 : A) sb ∈
        Algebra.adjoin K (Finset.univ.image gen : Set A_K) := by
      have hb_ne : algebraMap B K b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      have hmk_eq : IsLocalization.mk' (M := S) A_K (1 : A) sb =
          algebraMap K A_K (algebraMap B K b)⁻¹ := by
        apply (IsLocalization.map_units (M := S) A_K sb).mul_right_cancel
        have h1 := IsLocalization.mk'_spec (M := S) A_K (1 : A) sb
        rw [h1, map_one]
        symm
        change k_to_ak (algebraMap B K b)⁻¹ * algebraMap A A_K (ι b) = 1
        have h2 : algebraMap A A_K (ι b) = k_to_ak (algebraMap B K b) :=
          (IsLocalization.lift_eq hk_units b).symm
        rw [h2, ← map_mul, inv_mul_cancel₀ hb_ne, map_one]
      rw [hmk_eq]
      exact Subalgebra.algebraMap_mem _ _
    have ha_mem : algebraMap A A_K a ∈ Algebra.adjoin K (Finset.univ.image gen : Set A_K) :=
      h_all_mem a
    have hmul : IsLocalization.mk' (M := S) A_K a sb =
        algebraMap A A_K a * IsLocalization.mk' (M := S) A_K (1 : A) sb := by
      have hm := IsLocalization.mk'_mul (M := S) (S := A_K) a 1 (1 : S) sb
      simpa [mul_one, one_mul, IsLocalization.mk'_one] using hm
    rw [hmul]
    exact Subalgebra.mul_mem _ ha_mem hinv_unit
  obtain ⟨s, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg K A_K
  have hgen_int : ∀ i : Fin M, ∃ p : Polynomial (MvPolynomial (Fin s) K),
      p.Monic ∧ Polynomial.eval₂ g.toRingHom (algebraMap A A_K (gensA i)) p = 0 :=
    fun i => hg_int (algebraMap A A_K (gensA i))
  choose p_γ hp_γ_monic hp_γ_eq using hgen_int
  have hmk_g : ∀ j : Fin s, ∃ (a : A) (b : nonZeroDivisors B),
      g (MvPolynomial.X j) = IsLocalization.mk' (M := S) A_K a ⟨ι b, ⟨b, b.prop, rfl⟩⟩ := by
    intro j
    rcases IsLocalization.mk'_surjective S (g (MvPolynomial.X j)) with ⟨⟨a, s_elem⟩, heq⟩
    dsimp only at heq
    rcases s_elem with ⟨s₀, b, hb, hsb⟩
    refine ⟨a, ⟨b, hb⟩, ?_⟩
    rw [← heq]
    exact congrArg (IsLocalization.mk' (M := S) A_K a) (Subtype.ext hsb.symm)
  choose a_j b_j hb_j using hmk_g
  classical
  let coeffSet : Finset K :=
    (Finset.univ : Finset (Fin M)).biUnion fun i =>
      (Finset.range (p_γ i).natDegree).biUnion fun k =>
        ((p_γ i).coeff k).support.image fun α => ((p_γ i).coeff k).coeff α
  have hclear_finset : ∀ (F : Finset K), ∃ d : nonZeroDivisors B,
      ∀ x ∈ F, ∃ num : B, algebraMap B K num = algebraMap B K d * x := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert x F hx ih =>
      rcases ih with ⟨d₀, hd₀⟩
      rcases IsLocalization.surj (nonZeroDivisors B) x with ⟨⟨num_x, den_x⟩, hdx⟩
      refine ⟨den_x * d₀, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hyF
      · refine ⟨num_x * d₀, ?_⟩
        simp only [map_mul, Submonoid.coe_mul]
        calc
          algebraMap B K num_x * algebraMap B K d₀ =
              (y * algebraMap B K den_x) * algebraMap B K d₀ := by rw [← hdx]
          _ = (algebraMap B K den_x * algebraMap B K d₀) * y := by ring
      · rcases hd₀ y hyF with ⟨num_y, hnum_y⟩
        refine ⟨den_x * num_y, ?_⟩
        simp only [map_mul, Submonoid.coe_mul]
        rw [hnum_y]; ring
  rcases hclear_finset coeffSet with ⟨d₂, hd₂⟩
  let d₁ : nonZeroDivisors B := Finset.univ.prod b_j
  obtain ⟨d, hd_eq⟩ : ∃ d : nonZeroDivisors B, d = d₁ * d₂ := ⟨d₁ * d₂, rfl⟩
  have hd_ne : (d : B) ≠ 0 := nonZeroDivisors.ne_zero d.prop
  let B_h := Localization.Away (d : B)
  let A_h := Localization.Away (ι (d : B))
  have hd_nzd : (d : B) ∈ nonZeroDivisors B := d.prop
  have hpowB_le : Submonoid.powers (d : B) ≤ nonZeroDivisors B :=
    Submonoid.powers_le.mpr hd_nzd
  have hB_Bh_inj : Function.Injective (algebraMap B B_h) :=
    IsLocalization.injective B_h hpowB_le
  have : Nontrivial B_h := hB_Bh_inj.nontrivial
  let b_to_k : B_h →+* K :=
    IsLocalization.Away.lift (d : B)
      (Ne.isUnit (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.prop))
  have hb_to_k_inj : Function.Injective b_to_k := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases IsLocalization.mk'_surjective (Submonoid.powers (d : B)) x with
      ⟨⟨num, ⟨_, k, rfl⟩⟩, rfl⟩
    have hnum_k : algebraMap B K num = 0 := by
      let dk : Submonoid.powers (d : B) := ⟨(d : B) ^ k, k, rfl⟩
      have hmul := congrArg (· * algebraMap B K ((d : B) ^ k)) hx
      simp only [zero_mul] at hmul
      have h1 : b_to_k (IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h num dk) *
          b_to_k (algebraMap B B_h ((d : B) ^ k)) = algebraMap B K num := by
        rw [← map_mul]
        have hspec := IsLocalization.mk'_spec (M := Submonoid.powers (d : B)) B_h num dk
        rw [hspec]
        exact IsLocalization.Away.lift_eq _ _ _
      rw [IsLocalization.Away.lift_eq] at h1
      rw [← h1, hmul]
    have hnum0 : num = 0 := IsFractionRing.injective B K (hnum_k.trans (map_zero _).symm)
    simp [hnum0]
  let sd : S := ⟨ι (d : B), ⟨d, d.prop, rfl⟩⟩
  let a_to_ak : A_h →+* A_K :=
    IsLocalization.Away.lift (ι (d : B)) (IsLocalization.map_units (M := S) A_K sd)
  have ha_to_ak_inj : Function.Injective a_to_ak := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases IsLocalization.mk'_surjective (Submonoid.powers (ι (d : B))) x with
      ⟨⟨num, ⟨_, k, rfl⟩⟩, rfl⟩
    have hnum_ak : algebraMap A A_K num = 0 := by
      let idk : Submonoid.powers (ι (d : B)) := ⟨ι (d : B) ^ k, k, rfl⟩
      have h1 : a_to_ak (IsLocalization.mk' (M := Submonoid.powers (ι (d : B))) A_h num idk) *
          a_to_ak (algebraMap A A_h (ι (d : B) ^ k)) = algebraMap A A_K num := by
        rw [← map_mul,
          IsLocalization.mk'_spec (M := Submonoid.powers (ι (d : B))) A_h num idk]
        exact IsLocalization.Away.lift_eq _ _ _
      rw [hx, zero_mul] at h1
      exact h1.symm
    have hnum0 : num = 0 := hA_AK_inj (hnum_ak.trans (map_zero _).symm)
    simp [hnum0]
  let ι_h : B_h →ₐ[ℂ] A_h :=
    IsLocalization.Away.liftAlgHom (d : B)
      (f := (IsScalarTower.toAlgHom ℂ A A_h).comp ι)
      (by
        change IsUnit (algebraMap A A_h (ι (d : B)))
        exact IsLocalization.Away.algebraMap_isUnit (ι (d : B)))
  have hιh_base : ∀ z : B, a_to_ak (ι_h (algebraMap B B_h z)) = k_to_ak (algebraMap B K z) := by
    intro z
    have h1 : ι_h (algebraMap B B_h z) = algebraMap A A_h (ι z) := by
      dsimp only [ι_h]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl
    rw [h1, IsLocalization.Away.lift_eq (S := A_h)]
    exact (IsLocalization.lift_eq hk_units z).symm
  have hιh_compat : ∀ x : B_h, a_to_ak (ι_h x) = k_to_ak (b_to_k x) := by
    intro x
    rcases IsLocalization.mk'_surjective (Submonoid.powers (d : B)) x with
      ⟨⟨num, ⟨_, k, rfl⟩⟩, hx_eq⟩
    let dk : Submonoid.powers (d : B) := ⟨(d : B) ^ k, k, rfl⟩
    have hx' : x = IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h num dk := hx_eq.symm
    rw [hx']
    have h1 : IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h num dk *
        algebraMap B B_h ((d : B) ^ k) = algebraMap B B_h num :=
      IsLocalization.mk'_spec (M := Submonoid.powers (d : B)) B_h num dk
    have hpow_ne : k_to_ak (b_to_k (algebraMap B B_h ((d : B) ^ k))) ≠ 0 := by
      rw [IsLocalization.Away.lift_eq]
      have h0 : algebraMap B K ((d : B) ^ k) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (Submonoid.pow_mem _ d.prop k)
      exact fun hz => h0 (hK_AK_inj (hz.trans (map_zero _).symm))
    apply mul_right_cancel₀ hpow_ne
    calc
      a_to_ak (ι_h (IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h num dk)) *
          k_to_ak (b_to_k (algebraMap B B_h ((d : B) ^ k)))
          = a_to_ak (ι_h (IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h num dk)) *
              a_to_ak (ι_h (algebraMap B B_h ((d : B) ^ k))) := by
            rw [IsLocalization.Away.lift_eq (S := B_h), ← hιh_base]
      _ = a_to_ak (ι_h (algebraMap B B_h num)) := by
            rw [← map_mul, ← map_mul, h1]
      _ = k_to_ak (algebraMap B K num) := hιh_base num
      _ = k_to_ak (b_to_k (algebraMap B B_h num)) := by
            rw [IsLocalization.Away.lift_eq (S := B_h)]
      _ = k_to_ak (b_to_k (IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h num dk)) *
            k_to_ak (b_to_k (algebraMap B B_h ((d : B) ^ k))) := by
            rw [← map_mul, ← map_mul, h1]
  have hd₁_div : ∀ j : Fin s, ∃ qj : B, (d : B) = (b_j j : B) * qj := by
    intro j
    have hbd : (b_j j : B) ∣ (d₁ : B) := by
      have hprod : (d₁ : B) = ∏ k : Fin s, (b_j k : B) :=
        map_prod (nonZeroDivisors B).subtype b_j Finset.univ
      rw [hprod]
      exact Finset.dvd_prod_of_mem (fun k => (b_j k : B)) (Finset.mem_univ j)
    rcases hbd with ⟨r, hr⟩
    refine ⟨r * (d₂ : B), ?_⟩
    rw [hd_eq, Submonoid.coe_mul, hr]; ring
  choose q_j hq_j using hd₁_div
  let x_j : Fin s → A_h := fun j =>
    IsLocalization.mk' (M := Submonoid.powers (ι (d : B))) A_h (a_j j * ι (q_j j))
      ⟨ι (d : B), 1, pow_one _⟩
  let g_h : MvPolynomial (Fin s) B_h →ₐ[ℂ] A_h :=
    { toRingHom := MvPolynomial.eval₂Hom ι_h.toRingHom x_j
      commutes' := fun c => by
        change MvPolynomial.eval₂ ι_h.toRingHom x_j (MvPolynomial.C (algebraMap ℂ B_h c)) =
          algebraMap ℂ A_h c
        rw [MvPolynomial.eval₂_C]
        exact ι_h.commutes c }
  have hg_h_compat : ∀ Q : MvPolynomial (Fin s) B_h,
      a_to_ak (g_h Q) = g (MvPolynomial.map b_to_k Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C b =>
      rw [MvPolynomial.map_C]
      change a_to_ak (MvPolynomial.eval₂ ι_h.toRingHom x_j (MvPolynomial.C b)) =
        g (MvPolynomial.C (b_to_k b))
      rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq, g.commutes]
      exact hιh_compat b
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, hp₁, hp₂]
    | mul_X p₁ j hp₁ =>
      simp only [map_mul, MvPolynomial.map_X, hp₁]
      congr 1
      change a_to_ak (MvPolynomial.eval₂ ι_h.toRingHom x_j (MvPolynomial.X j)) = _
      rw [MvPolynomial.eval₂_X, hb_j j]
      have hne_s : algebraMap A A_K (ι (d : B)) ≠ 0 := by
        intro hz
        have : ι (d : B) = 0 := hA_AK_inj (hz.trans (map_zero _).symm)
        exact hd_ne (hι_inj (this.trans (map_zero _).symm))
      have hspec1 := IsLocalization.mk'_spec (M := Submonoid.powers (ι (d : B))) A_h
        (a_j j * ι (q_j j)) ⟨ι (d : B), 1, pow_one _⟩
      have hspec2 := IsLocalization.mk'_spec (M := S) A_K (a_j j)
        ⟨ι (b_j j : B), ⟨b_j j, (b_j j).prop, rfl⟩⟩
      apply mul_right_cancel₀ hne_s
      calc
        a_to_ak (x_j j) * algebraMap A A_K (ι (d : B))
            = a_to_ak (x_j j) * a_to_ak (algebraMap A A_h (ι (d : B))) := by
              congr 1; exact (IsLocalization.Away.lift_eq (ι (d : B)) _ _).symm
        _ = a_to_ak (algebraMap A A_h (a_j j * ι (q_j j))) := by
              rw [← map_mul]; exact congrArg a_to_ak hspec1
        _ = algebraMap A A_K (a_j j * ι (q_j j)) := IsLocalization.Away.lift_eq _ _ _
        _ = algebraMap A A_K (a_j j) * algebraMap A A_K (ι (q_j j)) := map_mul _ _ _
        _ = (IsLocalization.mk' (M := S) A_K (a_j j) ⟨ι (b_j j : B), ⟨b_j j, (b_j j).prop, rfl⟩⟩ *
              algebraMap A A_K (ι (b_j j : B))) * algebraMap A A_K (ι (q_j j)) := by
              rw [hspec2]
        _ = IsLocalization.mk' (M := S) A_K (a_j j) ⟨ι (b_j j : B), ⟨b_j j, (b_j j).prop, rfl⟩⟩ *
              algebraMap A A_K (ι (d : B)) := by
              rw [mul_assoc, ← map_mul, ← map_mul, ← hq_j j]
  have hg_h_inj : Function.Injective g_h := by
    intro x y hxy
    have h1 := congrArg a_to_ak hxy
    rw [hg_h_compat x, hg_h_compat y] at h1
    have h2 : MvPolynomial.map b_to_k x = MvPolynomial.map b_to_k y := hg_inj h1
    exact MvPolynomial.map_injective b_to_k hb_to_k_inj h2
  let Im := g_h.range
  have h_isInt : Algebra.IsIntegral Im A_h := by
    have hcoeff_lift : ∀ c ∈ coeffSet, ∃ cb : B_h, b_to_k cb = c := by
      intro c hc
      rcases hd₂ c hc with ⟨num_c, hnum_c⟩
      refine ⟨IsLocalization.mk' (M := Submonoid.powers (d : B)) B_h (num_c * (d₁ : B))
        ⟨(d : B), 1, pow_one _⟩, ?_⟩
      have hdk : algebraMap B K (d : B) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.prop
      apply mul_right_cancel₀ hdk
      have hspec := IsLocalization.mk'_spec (M := Submonoid.powers (d : B)) B_h
        (num_c * (d₁ : B)) ⟨(d : B), 1, pow_one _⟩
      have hspec_k := congrArg b_to_k hspec
      rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at hspec_k
      rw [hspec_k, hd_eq, Submonoid.coe_mul]
      simp only [map_mul]
      rw [hnum_c]
      ring
    have hgen_int_h : ∀ i : Fin M, IsIntegral Im (algebraMap A A_h (gensA i)) := by
      intro i
      let P := p_γ i
      let deg := P.natDegree
      have hcoeff_poly : ∀ k : ℕ, k < deg →
          ∃ qk : MvPolynomial (Fin s) B_h, MvPolynomial.map b_to_k qk = P.coeff k := by
        intro k hk
        have hsup : ∀ α ∈ (P.coeff k).support,
            ∃ cb : B_h, b_to_k cb = (P.coeff k).coeff α := fun α hα =>
          hcoeff_lift ((P.coeff k).coeff α) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
              Finset.mem_image_of_mem _ hα⟩⟩)
        choose cb hcb using hsup
        refine ⟨∑ α ∈ (P.coeff k).support.attach,
          MvPolynomial.monomial α.1 (cb α.1 α.2), ?_⟩
        rw [map_sum]
        conv_rhs => rw [(P.coeff k).as_sum]
        rw [← Finset.sum_attach (P.coeff k).support
          fun α => MvPolynomial.monomial α ((P.coeff k).coeff α)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.map_monomial, hcb α.1 α.2]
      choose qk hqk using hcoeff_poly
      let Q_coeffs : ℕ → MvPolynomial (Fin s) B_h := fun k =>
        if hk : k < deg then qk k hk else if k = deg then 1 else 0
      let Q : Polynomial (MvPolynomial (Fin s) B_h) :=
        ∑ k ∈ Finset.range (deg + 1), Polynomial.monomial k (Q_coeffs k)
      have hQ_coeff_lt : ∀ m, m < deg + 1 → Q.coeff m = Q_coeffs m := by
        intro m hm
        dsimp only [Q]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single m
          (fun j _ hj => Polynomial.coeff_monomial_of_ne (Q_coeffs j) (Ne.symm hj))
          (fun h => absurd (Finset.mem_range.mpr hm) h)]
        exact Polynomial.coeff_monomial_same m (Q_coeffs m)
      have hQ_coeff_gt : ∀ m, deg < m → Q.coeff m = 0 := by
        intro m hm
        dsimp only [Q]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < deg + 1 := Finset.mem_range.mp hj
        exact Polynomial.coeff_monomial_of_ne (Q_coeffs j) (by omega)
      have hQ_monic : Q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff]
        have hdeg_Q : Q.natDegree = deg := by
          refine le_antisymm ?_ ?_
          · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
            exact (Polynomial.natDegree_monomial_le _).trans
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          · refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [hQ_coeff_lt deg (Nat.lt_succ_self deg)]
            simp only [Q_coeffs, lt_irrefl, ↓reduceDIte, ↓reduceIte]
            exact one_ne_zero
        rw [hdeg_Q, hQ_coeff_lt deg (Nat.lt_succ_self deg)]
        simp only [Q_coeffs, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      let φ_Im : MvPolynomial (Fin s) B_h →+* Im :=
        (AlgHom.codRestrict g_h Im (fun x => ⟨x, rfl⟩)).toRingHom
      let ι_Im : Im →+* A_h := (Subalgebra.val Im).toRingHom
      let Q_Im : Polynomial Im := Q.map φ_Im
      have hQ_Im_monic : Q_Im.Monic := hQ_monic.map _
      have hQ_map : Q.map (MvPolynomial.map b_to_k) = P := by
        refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
        rw [Polynomial.coeff_map]
        by_cases hk : k < deg
        · rw [hQ_coeff_lt k (Nat.lt_succ_of_lt hk)]
          simp only [Q_coeffs, hk, ↓reduceDIte]
          exact hqk k hk
        · by_cases hkd : k = deg
          · subst hkd
            rw [hQ_coeff_lt deg (Nat.lt_succ_self deg)]
            simp only [Q_coeffs, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_one]
            exact (hp_γ_monic i).coeff_natDegree.symm
          · have hk_gt : deg < k := by omega
            rw [hQ_coeff_gt k hk_gt, map_zero,
              Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt]
      have hQ_eval : Polynomial.eval₂ ι_Im (algebraMap A A_h (gensA i)) Q_Im = 0 := by
        apply ha_to_ak_inj
        rw [map_zero]
        have heval_ak :
            a_to_ak (Polynomial.eval₂ ι_Im (algebraMap A A_h (gensA i)) Q_Im) =
            Polynomial.eval₂ g.toRingHom (algebraMap A A_K (gensA i)) P := by
          dsimp only [Q_Im]
          rw [← hQ_map, Polynomial.eval₂_map, Polynomial.eval₂_map]
          have h1 := Polynomial.hom_eval₂ Q (ι_Im.comp φ_Im) a_to_ak
            (algebraMap A A_h (gensA i))
          have h2 : a_to_ak (algebraMap A A_h (gensA i)) = algebraMap A A_K (gensA i) :=
            IsLocalization.Away.lift_eq (ι (d : B)) _ (gensA i)
          rw [h1, h2]
          congr 1
          exact RingHom.ext fun Q => hg_h_compat Q
        rw [heval_ak]
        exact hp_γ_eq i
      exact ⟨Q_Im, hQ_Im_monic, hQ_eval⟩
    let gensAh : Fin (M + 1) → A_h := fun i =>
      if hi : (i : ℕ) < M then algebraMap A A_h (gensA ⟨i, hi⟩)
      else IsLocalization.Away.invSelf (S := A_h) (ι (d : B))
    let S_Ah : Subalgebra Im A_h := Algebra.adjoin Im (Finset.univ.image gensAh : Set A_h)
    have h_all_mem_Ah : ∀ a : A, algebraMap A A_h a ∈ S_Ah := by
      intro a
      have ha_adjoin : a ∈ Algebra.adjoin ℂ (Set.range gensA) := by rw [hgens]; trivial
      induction ha_adjoin using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        have hi : gensAh ⟨i, Nat.lt_succ_of_lt i.isLt⟩ = algebraMap A A_h (gensA i) := by
          dsimp only [gensAh]
          split_ifs with h
          · rfl
          · exact absurd i.isLt h
        rw [← hi]
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem gensAh (Finset.mem_univ _)))
      | algebraMap c =>
        have hc : algebraMap A A_h (algebraMap ℂ A c) =
            algebraMap Im A_h (algebraMap ℂ Im c) := by
          rw [← IsScalarTower.algebraMap_apply ℂ A A_h,
            ← IsScalarTower.algebraMap_apply ℂ Im A_h]
        rw [hc]
        exact Subalgebra.algebraMap_mem S_Ah (algebraMap ℂ Im c)
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [map_add]; exact Subalgebra.add_mem S_Ah hy₁ hy₂
      | mul y₁ y₂ _ _ hy₁ hy₂ => rw [map_mul]; exact Subalgebra.mul_mem S_Ah hy₁ hy₂
    have htop_adjoin : S_Ah = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases IsLocalization.mk'_surjective (Submonoid.powers (ι (d : B))) x with
        ⟨⟨a, ⟨_, k, rfl⟩⟩, hx_eq⟩
      dsimp only at hx_eq
      have ha_eq : IsLocalization.mk' (M := Submonoid.powers (ι (d : B))) A_h a
          ⟨ι (d : B) ^ k, k, rfl⟩ =
          algebraMap A A_h a * (IsLocalization.Away.invSelf (S := A_h) (ι (d : B))) ^ k := by
        apply ((IsLocalization.Away.algebraMap_isUnit (S :=
          A_h) (ι (d : B))).pow k).mul_right_cancel
        have hspec := IsLocalization.mk'_spec (M := Submonoid.powers (ι (d : B))) A_h a
          ⟨ι (d : B) ^ k, k, rfl⟩
        have hcoe : ((⟨ι (d : B) ^ k, k, rfl⟩ : Submonoid.powers (ι (d : B))) : A) =
            ι (d : B) ^ k := rfl
        rw [hcoe, map_pow] at hspec
        rw [hspec, mul_assoc, ← mul_pow,
          mul_comm (IsLocalization.Away.invSelf (S := A_h) (ι (d : B))),
          IsLocalization.Away.mul_invSelf (S := A_h) (ι (d : B)), one_pow, mul_one]
      have h_inv_d_mem : IsLocalization.Away.invSelf (S := A_h) (ι (d : B)) ∈ S_Ah := by
        have hi : gensAh ⟨M, Nat.lt_succ_self _⟩ =
            IsLocalization.Away.invSelf (S := A_h) (ι (d : B)) := by
          dsimp only [gensAh]
          split_ifs with h
          · omega
          · rfl
        rw [← hi]
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem gensAh (Finset.mem_univ _)))
      rw [← hx_eq, ha_eq]
      exact Subalgebra.mul_mem S_Ah (h_all_mem_Ah a) (Subalgebra.pow_mem S_Ah h_inv_d_mem k)
    have hsub_int : (⊤ : Subalgebra Im A_h) ≤ integralClosure Im A_h := by
      rw [← htop_adjoin]
      refine Algebra.adjoin_le ?_
      rintro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, _, rfl⟩
      dsimp only [gensAh]
      split_ifs with hi
      · exact hgen_int_h ⟨i, hi⟩
      · have hinv_mem : IsLocalization.Away.invSelf (S := A_h) (ι (d : B)) ∈ Im := by
          refine ⟨MvPolynomial.C (IsLocalization.Away.invSelf (S := B_h) (d : B)), ?_⟩
          change MvPolynomial.eval₂ ι_h.toRingHom x_j
              (MvPolynomial.C (IsLocalization.Away.invSelf (S := B_h) (d : B))) =
            IsLocalization.Away.invSelf (S := A_h) (ι (d : B))
          rw [MvPolynomial.eval₂_C]
          apply (IsLocalization.Away.algebraMap_isUnit (ι (d : B))).mul_left_cancel
          rw [IsLocalization.Away.mul_invSelf (S := A_h) (ι (d : B))]
          have heq1 : algebraMap A A_h (ι (d : B)) =
              ι_h.toRingHom (algebraMap B B_h (d : B)) := by
            change algebraMap A A_h (ι (d : B)) = ι_h (algebraMap B B_h (d : B))
            dsimp only [ι_h]
            rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
            rfl
          rw [heq1, ← map_mul, IsLocalization.Away.mul_invSelf (S := B_h) (d : B), map_one]
        exact isIntegral_algebraMap
          (x := (⟨IsLocalization.Away.invSelf (S := A_h) (ι (d : B)), hinv_mem⟩ : Im))
    exact ⟨fun x => hsub_int trivial⟩
  refine ⟨d, s, g_h, hg_h_inj, ?_, h_isInt⟩
  intro b
  change MvPolynomial.eval₂ ι_h.toRingHom x_j (MvPolynomial.C (algebraMap B B_h b)) =
    algebraMap A A_h (ι b)
  rw [MvPolynomial.eval₂_C]
  change ι_h (algebraMap B B_h b) = _
  dsimp only [ι_h]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- Given `Ψ : Fin D → Localization.Away q` and nonzero `q`, there exists `h ∉ ker φ_A`
such that every point `p ∈ V(ker φ_A) \ V(h)` lies in the actual image `Ψ '' D(q)`. -/
private theorem open_image_contains_principal_open_away {N D : ℕ}
    (q : MvPolynomial (Fin N) ℂ) (hq : q ≠ 0)
    (Ψ : Fin D → Localization.Away q) :
    let R := MvPolynomial (Fin D) ℂ
    let A := Localization.Away q
    let φ_A : R →ₐ[ℂ] A := MvPolynomial.aeval Ψ
    let I : Ideal R := RingHom.ker φ_A.toRingHom
    ∃ h : R, h ∉ I ∧ ∀ p : Fin D → ℂ, (∀ P ∈ I, MvPolynomial.eval p P = 0) →
      MvPolynomial.eval p h ≠ 0 →
      ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        (fun j => IsLocalization.Away.liftAlgHom (S := A) q
          (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
          (Ψ j)) = p := by
  intro R A φ_A I
  let R₀ := MvPolynomial (Fin N) ℂ
  let B := R ⧸ I
  have hA_inj_R0 : Function.Injective (algebraMap R₀ A) :=
    IsLocalization.injective A (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq))
  have : Nontrivial A := hA_inj_R0.nontrivial
  have : IsDomain A := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq))
  let ι : B →ₐ[ℂ] A := Ideal.Quotient.liftₐ I φ_A fun _ h => h
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    rcases Ideal.Quotient.mk_surjective x with ⟨P, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨Q, rfl⟩
    rw [← sub_eq_zero, ← map_sub] at hxy
    have hPQ : P - Q ∈ I := hxy
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hPQ
  have : I.IsPrime := RingHom.ker_isPrime φ_A.toRingHom
  have : IsDomain B := Ideal.Quotient.isDomain I
  let gensA : Fin (N + 1) → A := fun i =>
    if hi : (i : ℕ) < N then algebraMap R₀ A (MvPolynomial.X ⟨i, hi⟩)
    else IsLocalization.Away.invSelf (S := A) q
  have hgens : Algebra.adjoin ℂ (Set.range gensA) = ⊤ := by
    have hp_mem : ∀ p : R₀, algebraMap R₀ A p ∈ Algebra.adjoin ℂ (Set.range gensA) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap R₀ A (MvPolynomial.C c) = algebraMap ℂ A c := by
          rw [← MvPolynomial.algebraMap_eq]
          exact (IsScalarTower.algebraMap_apply ℂ R₀ A c).symm
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact Subalgebra.add_mem _ hp₁ hp₂
      | mul_X p₁ i hp₁ =>
        rw [map_mul]
        refine Subalgebra.mul_mem _ hp₁ (Algebra.subset_adjoin ⟨⟨i, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩)
        dsimp only [gensA]
        split_ifs with h
        · rfl
        · exact absurd i.isLt h
    have hq_mem : IsLocalization.Away.invSelf (S := A) q ∈ Algebra.adjoin ℂ (Set.range gensA) := by
      refine Algebra.subset_adjoin ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
      dsimp only [gensA]
      split_ifs with h
      · omega
      · rfl
    rw [eq_top_iff]
    intro a _
    rcases IsLocalization.mk'_surjective (Submonoid.powers q) a with ⟨⟨p, ⟨_, k, rfl⟩⟩, ha_eq_x⟩
    dsimp only at ha_eq_x
    have ha_eq : IsLocalization.mk' (M := Submonoid.powers q) A p ⟨q ^ k, k, rfl⟩ =
        algebraMap R₀ A p * (IsLocalization.Away.invSelf (S := A) q) ^ k := by
      apply ((IsLocalization.Away.algebraMap_isUnit (S := A) q).pow k).mul_right_cancel
      have hspec := IsLocalization.mk'_spec (M := Submonoid.powers q) A p ⟨q ^ k, k, rfl⟩
      have hcoe : ((⟨q ^ k, k, rfl⟩ : Submonoid.powers q) : R₀) = q ^ k := rfl
      rw [hcoe, map_pow] at hspec
      rw [hspec, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf (S := A) q),
        IsLocalization.Away.mul_invSelf (S := A) q, one_pow, mul_one]
    rw [← ha_eq_x, ha_eq]
    exact Subalgebra.mul_mem _ (hp_mem p) (Subalgebra.pow_mem _ hq_mem k)
  obtain ⟨d, s, g_h, hg_h_inj, hg_h_C, h_isInt⟩ :=
    exists_principal_open_algHom_integral ι hι_inj gensA hgens
  have hd_ne : (d : B) ≠ 0 := nonZeroDivisors.ne_zero d.prop
  rcases Ideal.Quotient.mk_surjective (d : B) with ⟨h_rep, hh_rep⟩
  have hh_not_I : φ_A h_rep ≠ 0 := by
    intro h0
    have hmem : h_rep ∈ I := h0
    have hd0 : (d : B) = 0 := by rw [← hh_rep]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact hd_ne hd0
  refine ⟨h_rep, hh_not_I, fun p hp_vanish hp_h => ?_⟩
  let B_h := Localization.Away (d : B)
  let A_h := Localization.Away (ι (d : B))
  have : Algebra.FiniteType ℂ R := inferInstance
  have : Algebra.FiniteType ℂ R₀ := inferInstance
  have : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.trans (R := ℂ) (S := R₀) (A := A) inferInstance inferInstance
  have : Algebra.FiniteType ℂ A_h :=
    Algebra.FiniteType.trans (R := ℂ) (S := A) (A := A_h) inferInstance inferInstance
  let Im := g_h.range
  have : Algebra.IsIntegral Im A_h := h_isInt
  let ev_p : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval p) fun P hP => hp_vanish P hP
  have hev_p_d : ev_p (d : B) ≠ 0 := by
    rw [← hh_rep]
    change MvPolynomial.eval p h_rep ≠ 0
    exact hp_h
  let ev_ph : B_h →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (d : B) (Ne.isUnit hev_p_d)
  let ψ : MvPolynomial (Fin s) B_h →ₐ[ℂ] ℂ :=
    { toRingHom := MvPolynomial.eval₂Hom ev_ph.toRingHom (fun _ => 0)
      commutes' := fun c => by
        change MvPolynomial.eval₂ ev_ph.toRingHom (fun _ => 0)
          (MvPolynomial.C (algebraMap ℂ B_h c)) = c
        rw [MvPolynomial.eval₂_C]
        exact ev_ph.commutes c }
  have hψ_surj : Function.Surjective ψ := fun c =>
    ⟨MvPolynomial.C (algebraMap ℂ B_h c), by
      rw [← MvPolynomial.algebraMap_eq]
      exact ψ.commutes c⟩
  let e : MvPolynomial (Fin s) B_h ≃ₐ[ℂ] Im := AlgEquiv.ofInjective g_h hg_h_inj
  let ψ_Im : Im →ₐ[ℂ] ℂ := ψ.comp e.symm.toAlgHom
  have hψ_Im_surj : Function.Surjective ψ_Im := hψ_surj.comp e.symm.surjective
  let m : Ideal Im := RingHom.ker ψ_Im.toRingHom
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ_Im.toRingHom hψ_Im_surj
  have hinj_Im_Ah : Function.Injective (algebraMap Im A_h) := Subtype.val_injective
  obtain ⟨P_Ah, _, hP_under⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := Im) (S := A_h) m (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj_Im_Ah]
      exact bot_le)
  obtain ⟨φ, hφ_ker⟩ := algHom_of_isMaximal_of_finiteType P_Ah
  let z : Fin N → ℂ := fun i => φ (algebraMap A A_h (algebraMap R₀ A (MvPolynomial.X i)))
  have hqz : MvPolynomial.eval z q ≠ 0 := by
    have hcomp : (MvPolynomial.aeval z : R₀ →ₐ[ℂ] ℂ) =
        φ.comp ((IsScalarTower.toAlgHom ℂ A A_h).comp (IsScalarTower.toAlgHom ℂ R₀ A)) := by
      ext i
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
        IsScalarTower.coe_toAlgHom', z]
      rfl
    have hq_eval : MvPolynomial.eval z q = φ (algebraMap A A_h (algebraMap R₀ A q)) :=
      congrFun (congrArg DFunLike.coe hcomp) q
    rw [hq_eval]
    intro h0
    have hunit : IsUnit (algebraMap A A_h (algebraMap R₀ A q)) :=
      (IsLocalization.Away.algebraMap_isUnit q).map (algebraMap A A_h)
    have h1 := hunit.map φ.toRingHom
    change IsUnit (φ (algebraMap A A_h (algebraMap R₀ A q))) at h1
    rw [h0] at h1
    exact not_isUnit_zero h1
  refine ⟨z, hqz, ?_⟩
  ext j
  have hcomp1 : ∀ b : B_h, φ (g_h (MvPolynomial.C b)) = ev_ph b := by
    intro b
    have hmem_m : (⟨g_h (MvPolynomial.C b), AlgHom.mem_range_self g_h (MvPolynomial.C b)⟩ : Im) -
        algebraMap ℂ Im (ev_ph b) ∈ m := by
      rw [RingHom.mem_ker]
      change ψ (e.symm (⟨g_h (MvPolynomial.C b), AlgHom.mem_range_self g_h (MvPolynomial.C b)⟩ -
        algebraMap ℂ Im (ev_ph b))) = 0
      have he1 : e.symm ⟨g_h (MvPolynomial.C b), AlgHom.mem_range_self g_h (MvPolynomial.C b)⟩ =
          MvPolynomial.C b := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Subtype.ext (AlgEquiv.ofInjective_apply g_h hg_h_inj (MvPolynomial.C b)).symm
      have he2 : e.symm (algebraMap ℂ Im (ev_ph b)) =
          algebraMap ℂ (MvPolynomial (Fin s) B_h) (ev_ph b) :=
        e.symm.commutes (ev_ph b)
      rw [map_sub, he1, he2, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      change MvPolynomial.eval₂ ev_ph.toRingHom (fun _ => 0) (MvPolynomial.C b) - ev_ph b = 0
      rw [MvPolynomial.eval₂_C]
      exact sub_self (ev_ph b)
    have hdiff : (g_h (MvPolynomial.C b) - algebraMap ℂ A_h (ev_ph b)) ∈ P_Ah :=
      Ideal.mem_comap.mp (hP_under.symm.le hmem_m)
    have hzero : φ (g_h (MvPolynomial.C b) - algebraMap ℂ A_h (ev_ph b)) = 0 := by
      rw [← RingHom.mem_ker]
      change _ ∈ RingHom.ker φ.toRingHom
      rw [hφ_ker]
      exact hdiff
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at hzero
    exact hzero
  let ev_z : A →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (S := A) q
    (Ne.isUnit (show (MvPolynomial.aeval z : R₀ →ₐ[ℂ] ℂ) q ≠ 0 from hqz))
  have hev_z_eq : ev_z.toRingHom = (φ.comp (IsScalarTower.toAlgHom ℂ A A_h)).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers q) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, ← MvPolynomial.algebraMap_eq,
        AlgHom.toRingHom_eq_coe]
      change ev_z (algebraMap R₀ A (algebraMap ℂ R₀ c)) =
        φ (algebraMap A A_h (algebraMap R₀ A (algebraMap ℂ R₀ c)))
      rw [← IsScalarTower.algebraMap_apply ℂ R₀ A, ev_z.commutes,
        ← IsScalarTower.algebraMap_apply ℂ A A_h, φ.commutes]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe]
      change ev_z (algebraMap R₀ A (MvPolynomial.X i)) =
        φ (algebraMap A A_h (algebraMap R₀ A (MvPolynomial.X i)))
      dsimp only [ev_z]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      change MvPolynomial.aeval z (MvPolynomial.X i) = z i
      exact MvPolynomial.aeval_X z i
  have hev_j : ev_z (Ψ j) = φ (algebraMap A A_h (Ψ j)) :=
    congrFun (congrArg DFunLike.coe hev_z_eq) (Ψ j)
  rw [hev_j]
  have hRHS : algebraMap A A_h (Ψ j) =
      g_h (MvPolynomial.C (algebraMap B B_h (Ideal.Quotient.mk I (MvPolynomial.X j)))) := by
    have h1 : ι (Ideal.Quotient.mk I (MvPolynomial.X j)) = Ψ j := by
      change φ_A (MvPolynomial.X j) = Ψ j
      exact MvPolynomial.aeval_X Ψ j
    rw [← h1]
    exact (hg_h_C (Ideal.Quotient.mk I (MvPolynomial.X j))).symm
  rw [hRHS, hcomp1]
  dsimp only [ev_ph, ev_p]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change MvPolynomial.aeval p (MvPolynomial.X j) = p j
  exact MvPolynomial.aeval_X p j

private theorem mem_closure_of_mem_zeroLocus_ker_away {N D : ℕ}
    (q : MvPolynomial (Fin N) ℂ) (hq : q ≠ 0)
    (Ψ : Fin D → Localization.Away q) (p : Fin D → ℂ)
    (hp : ∀ P : MvPolynomial (Fin D) ℂ,
      (∀ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        MvPolynomial.eval
          (fun i => IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
            (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
            (Ψ i)) P = 0) →
      MvPolynomial.eval p P = 0) :
    p ∈ closure {x : Fin D → ℂ | ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
      x = fun i => IsLocalization.Away.liftAlgHom (S := Localization.Away q) q
        (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
        (Ψ i)} := by
  let R := MvPolynomial (Fin D) ℂ
  let A := Localization.Away q
  let Ψ' : Fin D → A := fun i => Ψ i - algebraMap ℂ A (p i)
  let φ_A : R →ₐ[ℂ] A := MvPolynomial.aeval Ψ
  let φ_A' : R →ₐ[ℂ] A := MvPolynomial.aeval Ψ'
  let I' : Ideal R := RingHom.ker φ_A'.toRingHom
  have hA_dom : IsDomain A := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hq))
  have : I'.IsPrime := RingHom.ker_isPrime φ_A'.toRingHom
  have h0 : ∀ P ∈ I', MvPolynomial.eval 0 P = 0 := by
    intro P hP
    let shift : R →ₐ[ℂ] R := MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (p j)
    have hcomp : φ_A' = φ_A.comp shift := by
      ext j
      have hL : φ_A' (MvPolynomial.X j) = Ψ j - algebraMap ℂ A (p j) := by
        dsimp only [φ_A', Ψ']
        rw [MvPolynomial.aeval_X]
      have hR : φ_A (shift (MvPolynomial.X j)) = Ψ j - algebraMap ℂ A (p j) := by
        dsimp only [shift, φ_A]
        rw [MvPolynomial.aeval_X, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      exact hL.trans hR.symm
    have hker : φ_A (shift P) = 0 := by
      change φ_A' P = 0 at hP
      rwa [hcomp, AlgHom.coe_comp, Function.comp_apply] at hP
    have h_vanish : ∀ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        MvPolynomial.eval
          (fun i => IsLocalization.Away.liftAlgHom (S := A) q
            (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
            (Ψ i)) (shift P) = 0 := by
      intro z hz
      let ev_z : A →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (S := A) q
        (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
      have hev := congrArg ev_z hker
      rw [map_zero] at hev
      have hcomp_z : ev_z.comp φ_A = MvPolynomial.aeval (fun i => ev_z (Ψ i)) := by
        ext i; simp [φ_A]
      have h1 := congrFun (congrArg DFunLike.coe hcomp_z) (shift P)
      change ev_z (φ_A (shift P)) = MvPolynomial.eval (fun i => ev_z (Ψ i)) (shift P) at h1
      rw [hev] at h1
      exact h1.symm
    have hp_shift := hp (shift P) h_vanish
    have heval_shift : MvPolynomial.eval p (shift P) = MvPolynomial.eval 0 P := by
      have hcomp_s : (MvPolynomial.aeval p).comp shift = MvPolynomial.aeval (0 : Fin D → ℂ) := by
        ext j; simp [shift]
      exact congrFun (congrArg DFunLike.coe hcomp_s) P
    rwa [← heval_shift]
  obtain ⟨h, hh, hh_open⟩ := open_image_contains_principal_open_away q hq Ψ'
  have hmem0 : (0 : Fin D → ℂ) ∈ closure {x : Fin D → ℂ |
      (∀ P ∈ I', MvPolynomial.eval x P = 0) ∧ MvPolynomial.eval x h ≠ 0} :=
    mem_closure_principal_open I' h0 hh
  have hsub : {x : Fin D → ℂ | (∀ P ∈ I', MvPolynomial.eval x P = 0) ∧ MvPolynomial.eval x h ≠ 0} ⊆
      {x : Fin D → ℂ | ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        x = fun i => IsLocalization.Away.liftAlgHom (S := A) q
          (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
          (Ψ' i)} := by
    rintro x ⟨hx1, hx2⟩
    rcases hh_open x hx1 hx2 with ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  have hcl0 : (0 : Fin D → ℂ) ∈ closure {x : Fin D → ℂ |
      ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        x = fun i => IsLocalization.Away.liftAlgHom (S := A) q
          (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
          (Ψ' i)} :=
    closure_mono hsub hmem0
  have hadd_mem : (fun x : Fin D → ℂ => p + x) ''
      closure {x : Fin D → ℂ | ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        x = fun i => IsLocalization.Away.liftAlgHom (S := A) q
          (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
          (Ψ' i)} ⊆
      closure {x : Fin D → ℂ | ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
        x = fun i => IsLocalization.Away.liftAlgHom (S := A) q
          (Ne.isUnit (show (MvPolynomial.aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
          (Ψ i)} := by
    refine (image_closure_subset_closure_image (continuous_const.add continuous_id)).trans
      (closure_mono ?_)
    rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    ext i
    simp [Ψ', map_sub, AlgHom.commutes]
  exact hadd_mem ⟨0, hcl0, by simp⟩

theorem mem_closure_of_mem_zeroLocus_ker_frac {N D : ℕ}
    (Φ : Fin D → MvPolynomial (Fin N) ℂ) (denExp : Fin D → ℕ)
    (q : MvPolynomial (Fin N) ℂ) (hq : q ≠ 0) (p : Fin D → ℂ)
    (hp : ∀ P : MvPolynomial (Fin D) ℂ,
      (∀ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 →
        MvPolynomial.eval
          (fun i => MvPolynomial.eval z (Φ i) / (MvPolynomial.eval z q) ^ denExp i) P = 0) →
      MvPolynomial.eval p P = 0) :
    p ∈ closure {x : Fin D → ℂ | ∃ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 ∧
      x = fun i => MvPolynomial.eval z (Φ i) / (MvPolynomial.eval z q) ^ denExp i} := by
  let R₀ := MvPolynomial (Fin N) ℂ
  let A := Localization.Away q
  let Ψ : Fin D → A := fun i =>
    algebraMap R₀ A (Φ i) * (IsLocalization.Away.invSelf (S := A) q) ^ denExp i
  have h_eval : ∀ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0) (i : Fin D),
      IsLocalization.Away.liftAlgHom (S := A) q
        (Ne.isUnit (show (MvPolynomial.aeval z : R₀ →ₐ[ℂ] ℂ) q ≠ 0 from hz)) (Ψ i) =
        MvPolynomial.eval z (Φ i) / (MvPolynomial.eval z q) ^ denExp i := by
    intro z hz i
    let ev_z : A →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (S := A) q
      (Ne.isUnit (show (MvPolynomial.aeval z : R₀ →ₐ[ℂ] ℂ) q ≠ 0 from hz))
    have hq_ev : ev_z (algebraMap R₀ A q) = MvPolynomial.eval z q := by
      dsimp only [ev_z]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      rfl
    have hinv_ev : ev_z (IsLocalization.Away.invSelf (S := A) q) = (MvPolynomial.eval z q)⁻¹ := by
      apply mul_left_cancel₀ hz
      rw [← hq_ev, ← map_mul, IsLocalization.Away.mul_invSelf (S := A) q, map_one, hq_ev,
        mul_inv_cancel₀ hz]
    dsimp only [Ψ]
    rw [map_mul, map_pow, hinv_ev, div_eq_mul_inv, inv_pow]
    congr 1
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hres := mem_closure_of_mem_zeroLocus_ker_away q hq Ψ p fun P hP => hp P fun z hz => by
    have h1 := hP z hz
    simpa only [funext (h_eval z hz)] using h1
  have hset : {x : Fin D → ℂ | ∃ (z : Fin N → ℂ) (hz : MvPolynomial.eval z q ≠ 0),
      x = fun i => IsLocalization.Away.liftAlgHom (S := A) q
        (Ne.isUnit (show (MvPolynomial.aeval z : R₀ →ₐ[ℂ] ℂ) q ≠ 0 from hz)) (Ψ i)} =
      {x : Fin D → ℂ | ∃ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 ∧
        x = fun i => MvPolynomial.eval z (Φ i) / (MvPolynomial.eval z q) ^ denExp i} := by
    ext x
    exact ⟨fun ⟨z, hz, hx⟩ => ⟨z, hz, hx.trans (funext (h_eval z hz))⟩,
      fun ⟨z, hz, hx⟩ => ⟨z, hz, hx.trans (funext (h_eval z hz)).symm⟩⟩
  rwa [← hset]

theorem mem_closure_of_mem_zeroLocus_ker {N D : ℕ}
    (Φ : Fin D → MvPolynomial (Fin N) ℂ) (q : MvPolynomial (Fin N) ℂ) (hq : q ≠ 0)
    (p : Fin D → ℂ)
    (hp : ∀ P : MvPolynomial (Fin D) ℂ,
      (∀ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 →
        MvPolynomial.eval (fun i => MvPolynomial.eval z (Φ i)) P = 0) →
      MvPolynomial.eval p P = 0) :
    p ∈ closure {x : Fin D → ℂ | ∃ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 ∧
      x = fun i => MvPolynomial.eval z (Φ i)} := by
  simpa using mem_closure_of_mem_zeroLocus_ker_frac Φ (fun _ => 0) q hq p (by simpa using hp)

end AlgebraicHelpers

end Papers.arxiv_2503_22633

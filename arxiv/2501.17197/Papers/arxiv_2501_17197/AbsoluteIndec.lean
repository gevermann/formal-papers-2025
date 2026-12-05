module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morton E. Harris, "A Classification of the
   Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in
   Finite Group Modular Representation Theory", arXiv:2501.17197 (v5),
   https://arxiv.org/abs/2501.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17197.BasicProperties

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Irreducible

/-!
# Remark 4 (Absolute Simplicity and Absolute Indecomposability) and Top-Subfield Descent

This module formalizes **Remark 4** of Morton E. Harris, *A Classification of the Isomorphism
Types of Indecomposable and Simple Modules that Refines the Green Theory in Finite Group Modular
Representation Theory* (`arXiv:2501.17197v5`), together with convenience descent wrappers at the
top subfield `⊤ : Subfield Φ` used in Theorems 6 and 7:

- `remark4_absolutely_simple`: every finite-dimensional simple `ΦG`-module over an algebraically
  closed field `Φ` remains simple after base change to any field extension `L / Φ`.
- `remark4_absolutely_indecomposable`: every finite-dimensional indecomposable `ΦG`-module over
  an algebraically closed field `Φ` remains indecomposable after base change to any field
  extension `L / Φ`.
- `repBaseChangeRestrictScalarsTopIso`, `repRestrictScalarsBaseChangeTopIso`,
  `exists_finite_subfield_descent_full`, `exists_finite_subfield_iso_descent_full`: finite-subfield
  descent directly from `Rep Φ G` by passing through `⊤ : Subfield Φ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Papers.arxiv_2501_17197

universe u

noncomputable section

/-! ### Remark 4: Absolute simplicity and absolute indecomposability -/

section Remark4

/-- **Remark 4 (simple case)** of Harris (`arXiv:2501.17197v5`): every finite-dimensional simple
`ΦG`-module over an algebraically closed field `Φ` is absolutely simple (remains simple after base
change to any field extension `L / Φ`). -/
theorem remark4_absolutely_simple {Φ L G : Type u} [Field Φ] [IsAlgClosed Φ] [Field L] [Group G]
    [Algebra Φ L] (M : Rep.{u} Φ G) [Module.Finite Φ M] [Simple M] :
    Simple ((repBaseChange L).obj M) := by
  have hIrr : M.ρ.IsIrreducible := Rep.isIrreducible_of_simple M
  have hNonZ : ¬ IsZero ((repBaseChange L).obj M) :=
    not_isZero_repBaseChange (Simple.not_isZero M)
  let ρL : Representation L G (L ⊗[Φ] M.V) := M.ρ.baseChange L
  have hNontriv : Nontrivial (L ⊗[Φ] M.V) :=
    not_subsingleton_iff_nontrivial.mp fun hSub ↦ hNonZ ((Rep.isZero_iff _).mpr hSub)
  refine (Rep.simple_iff_isIrreducible _).mpr ?_
  change Representation.IsIrreducible ρL
  have _ : Nontrivial (Subrepresentation ρL) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : L ⊗[Φ] M.V)
    refine ⟨⟨⊥, ⊤, fun h ↦ hx ?_⟩⟩
    exact (show x ∈ (⊥ : Subrepresentation ρL).toSubmodule from h ▸ Submodule.mem_top)
  refine ⟨fun (P : Subrepresentation ρL) ↦ ?_⟩
  by_cases hP0 : P = ⊥
  · exact Or.inl hP0
  · right
    have hSubNe : P.toSubmodule ≠ ⊥ := fun h ↦ hP0 (Subrepresentation.ext h)
    obtain ⟨z, hzP, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSubNe
    let eComm : L ⊗[Φ] M.V ≃ₗ[Φ] M.V ⊗[Φ] L := TensorProduct.comm Φ L M.V
    let P' : Submodule Φ (M.V ⊗[Φ] L) := (P.toSubmodule.restrictScalars Φ).map eComm.toLinearMap
    have hP'_inv : ∀ g : G, ∀ w ∈ P', (M.ρ g).rTensor L w ∈ P' := by
      have heComm_ρ (g : G) (x : L ⊗[Φ] M.V) :
          eComm (ρL g x) = (M.ρ g).rTensor L (eComm x) := by
        induction x using TensorProduct.inductionOn with
        | tmul a v =>
          simp [eComm, ρL, Representation.baseChange_apply, LinearMap.baseChange_tmul]
        | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rintro g _ ⟨x, hxP, rfl⟩
      exact ⟨ρL g x, P.apply_mem_toSubmodule g hxP, heComm_ρ g x⟩
    have hz'_mem : eComm z ∈ P' := ⟨z, hzP, rfl⟩
    have hz'_ne : eComm z ≠ 0 := fun h ↦ hz0 (eComm.injective (h.trans (map_zero eComm).symm))
    obtain ⟨m, hm0, htmul⟩ :=
      Representation.exists_ne_zero_forall_tmul_mem M.ρ hIrr hP'_inv hz'_mem hz'_ne
    have hmem_m (v : M.V) : m ⊗ₜ[Φ] v ∈ P.toSubmodule := by
      obtain ⟨x, hxP, hxEq⟩ := htmul v
      have hx : x = m ⊗ₜ[Φ] v := eComm.injective (by simpa [eComm] using hxEq)
      exact hx ▸ hxP
    have hall : ∀ x : L ⊗[Φ] M.V, x ∈ P.toSubmodule := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        have hsm : (a * m⁻¹) • (m ⊗ₜ[Φ] v) = a ⊗ₜ[Φ] v := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
        rw [← hsm]
        exact P.toSubmodule.smul_mem (a * m⁻¹) (hmem_m v)
      | add x₁ x₂ h₁ h₂ => exact P.toSubmodule.add_mem h₁ h₂
    exact Subrepresentation.ext (eq_top_iff.mpr fun x _ ↦ hall x)

private lemma isUnit_of_mul_eq_one_of_finiteDimensional {Φ A : Type*} [Field Φ] [Ring A]
    [Algebra Φ A] [Module.Finite Φ A] {x y : A} (hxy : x * y = 1) : IsUnit x := by
  let f : A →ₗ[Φ] A := LinearMap.mulLeft Φ x
  have hf_surj : Function.Surjective f := fun a ↦ ⟨y * a, by simp [f, ← mul_assoc, hxy]⟩
  have hf_inj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hf_surj
  have hyx : y * x = 1 := hf_inj (by simp [f, ← mul_assoc, hxy])
  exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩

private lemma isUnit_of_mul_isUnit_left_of_finiteDimensional {Φ A : Type*} [Field Φ] [Ring A]
    [Algebra Φ A] [Module.Finite Φ A] {a x : A} (h : IsUnit (a * x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h
  let y : A := u.inv * a
  have h2 : y * x = 1 := by
    calc y * x = u.inv * (a * x) := mul_assoc _ _ _
      _ = u.inv * u.val := by rw [hu]
      _ = 1 := u.inv_val
  let f : A →ₗ[Φ] A := LinearMap.mulLeft Φ y
  have hf_surj : Function.Surjective f := fun b ↦ ⟨x * b, by
    change y * (x * b) = b
    rw [← mul_assoc, h2, one_mul]⟩
  have hf_inj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hf_surj
  have hxy : x * y = 1 := hf_inj (by
    change y * (x * y) = y * 1
    rw [← mul_assoc, h2, one_mul, mul_one])
  exact isUnit_of_mul_eq_one_of_finiteDimensional (Φ := Φ) hxy

private lemma isUnit_of_mul_isUnit_right_of_finiteDimensional {Φ A : Type*} [Field Φ] [Ring A]
    [Algebra Φ A] [Module.Finite Φ A] {x a : A} (h : IsUnit (x * a)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h
  exact isUnit_of_mul_eq_one_of_finiteDimensional (Φ := Φ) (y := a * u.inv) (by
    rw [← mul_assoc, ← hu, u.val_inv])

/-- `n`-th power of a `Φ`-subspace `J ≤ A` in a `Φ`-algebra `A`. -/
private def idealPow {Φ A : Type*} [Field Φ] [Ring A] [Algebra Φ A]
    (J : Submodule Φ A) : ℕ → Submodule Φ A
  | 0 => ⊤
  | n + 1 => Submodule.span Φ { z : A | ∃ j ∈ J, ∃ x ∈ idealPow J n, z = j * x }

/-- Base change of a finite-dimensional local algebra over an algebraically closed field `Φ` to
any field extension `L / Φ` remains a local ring. -/
private lemma isLocalRing_tensorProduct_of_isLocalRing_of_isAlgClosed {Φ L A : Type u}
    [Field Φ] [IsAlgClosed Φ] [Field L] [Algebra Φ L] [Ring A] [Algebra Φ A]
    [Module.Finite Φ A] [IsLocalRing A] :
    IsLocalRing (L ⊗[Φ] A) := by
  classical
  have hJ_mul_left (a x : A) (hx : x ∈ nonunits A) : a * x ∈ nonunits A :=
    fun h ↦ hx (isUnit_of_mul_isUnit_left_of_finiteDimensional (Φ := Φ) h)
  have hJ_mul_right (x a : A) (hx : x ∈ nonunits A) : x * a ∈ nonunits A :=
    fun h ↦ hx (isUnit_of_mul_isUnit_right_of_finiteDimensional (Φ := Φ) h)
  let J : Submodule Φ A :=
    { carrier := nonunits A
      zero_mem' := zero_mem_nonunits.mpr zero_ne_one
      add_mem' := fun ha hb ↦ IsLocalRing.nonunits_add ha hb
      smul_mem' := fun c x hx ↦ by
        rw [Algebra.smul_def]
        exact hJ_mul_left _ _ hx }
  let Jpow : ℕ → Submodule Φ A := idealPow J
  have hJpow_anti : ∀ n : ℕ, Jpow (n + 1) ≤ Jpow n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ k ih =>
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, x, hx, rfl⟩
      exact Submodule.subset_span ⟨j, hj, x, ih hx, rfl⟩
  have hstab : ∃ N : ℕ, Jpow (N + 1) = Jpow N := by
    let S : Set ℕ := Set.range fun n : ℕ ↦ Module.finrank Φ (Jpow n)
    have hS : S.Nonempty := ⟨_, 0, rfl⟩
    let m : ℕ := WellFounded.min wellFounded_lt S hS
    have hm : m ∈ S := WellFounded.min_mem wellFounded_lt S hS
    obtain ⟨N, hN⟩ := hm
    have hle : Module.finrank Φ (Jpow (N + 1)) ≤ Module.finrank Φ (Jpow N) :=
      Submodule.finrank_mono (hJpow_anti N)
    have hge : Module.finrank Φ (Jpow N) ≤ Module.finrank Φ (Jpow (N + 1)) := by
      dsimp only at hN
      rw [hN]
      exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt S ⟨N + 1, rfl⟩)
    exact ⟨N, Submodule.eq_of_le_of_finrank_eq (hJpow_anti N) (le_antisymm hle hge)⟩
  obtain ⟨N, hN_eq⟩ := hstab
  have hJpow_bot : Jpow N = ⊥ := Classical.byContradiction fun hne ↦ by
    let Gen (k : ℕ) : Prop :=
      ∃ s : Finset A, s.card = k ∧ (∀ x ∈ s, x ∈ Jpow N) ∧
        ∀ y ∈ Jpow N, ∃ c : A → A, y = ∑ x ∈ s, c x * x
    have hGen_ex : ∃ k, Gen k := by
      let b := Module.finBasis Φ (Jpow N)
      let s : Finset A := Finset.univ.image (fun i ↦ (b i : A))
      refine ⟨s.card, s, rfl, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (b i).2
      · intro y hy
        let v : Jpow N := ⟨y, hy⟩
        have hv : y = ∑ i, b.repr v i • (b i : A) := by
          have hsum := congrArg Subtype.val (b.sum_repr v)
          rw [Submodule.coe_sum] at hsum
          exact hsum.symm
        let c : A → A := fun x ↦
          ∑ i ∈ Finset.univ.filter (fun i ↦ (b i : A) = x), algebraMap Φ A (b.repr v i)
        refine ⟨c, ?_⟩
        rw [hv]
        calc ∑ i, b.repr v i • (b i : A)
            = ∑ i, algebraMap Φ A (b.repr v i) * (b i : A) := by
              simp_rw [Algebra.smul_def]
          _ = ∑ x ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ (b i : A) = x),
                algebraMap Φ A (b.repr v i) * (b i : A) := by
              exact (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem _
                (Finset.mem_univ i)) _).symm
          _ = ∑ x ∈ s, c x * x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp only [c, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.mp hi).2]
    obtain ⟨s, hs_card, hs_mem, hs_gen⟩ := Nat.find_spec hGen_ex
    have hs_ne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨c, rfl⟩ := hs_gen y hy
      simp [hempty]
    obtain ⟨x₀, hx₀s⟩ := hs_ne
    have hx₀_next : x₀ ∈ Jpow (N + 1) := hN_eq.symm ▸ hs_mem x₀ hx₀s
    have hcoeff_J : ∃ b : A → A, (∀ x ∈ s, b x ∈ J) ∧ x₀ = ∑ x ∈ s, b x * x := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₀_next
      · rintro _ ⟨j, hj, y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := hs_gen y hy
        refine ⟨fun x ↦ j * c x, fun x _ ↦ hJ_mul_right j (c x) hj, ?_⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ (mul_assoc j (c x) x).symm
      · exact ⟨fun _ ↦ 0, fun _ _ ↦ J.zero_mem, by simp⟩
      · rintro u v _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
        refine ⟨fun x ↦ b₁ x + b₂ x, fun x hx ↦ J.add_mem (hb₁ x hx) (hb₂ x hx), ?_⟩
        simp [add_mul, Finset.sum_add_distrib]
      · rintro r u _ ⟨b₁, hb₁, rfl⟩
        refine ⟨fun x ↦ r • b₁ x, fun x hx ↦ J.smul_mem r (hb₁ x hx), ?_⟩
        simp [Finset.smul_sum]
    obtain ⟨b, hbJ, hx₀_eq⟩ := hcoeff_J
    have h1sub_unit : IsUnit (1 - b x₀) := by
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := 1 - b x₀) (b := b x₀)
          (sub_add_cancel _ _) with hu | hb
      · exact hu
      · exact (hbJ x₀ hx₀s hb).elim
    obtain ⟨u, hu⟩ := h1sub_unit
    have hx₀_erased : x₀ = ∑ x ∈ s.erase x₀, (u.inv * b x) * x := by
      have hsplit : x₀ = b x₀ * x₀ + ∑ x ∈ s.erase x₀, b x * x :=
        hx₀_eq.trans (Finset.add_sum_erase s (fun x ↦ b x * x) hx₀s).symm
      have hsub : (1 - b x₀) * x₀ = ∑ x ∈ s.erase x₀, b x * x := by
        rw [sub_mul, one_mul, sub_eq_iff_eq_add']
        exact hsplit
      have hmul := congrArg (u.inv * ·) hsub
      rw [← mul_assoc, ← hu, u.inv_val, one_mul, Finset.mul_sum] at hmul
      exact hmul.trans (Finset.sum_congr rfl fun x _ ↦ (mul_assoc u.inv (b x) x).symm)
    have hGen_lt : Gen (s.erase x₀).card := by
      refine ⟨s.erase x₀, rfl, fun x hx ↦ hs_mem x (Finset.mem_of_mem_erase hx), fun y hy ↦ ?_⟩
      obtain ⟨c, rfl⟩ := hs_gen y hy
      refine ⟨fun x ↦ c x + c x₀ * (u.inv * b x), ?_⟩
      calc ∑ x ∈ s, c x * x
          = c x₀ * x₀ + ∑ x ∈ s.erase x₀, c x * x :=
            (Finset.add_sum_erase s (fun x ↦ c x * x) hx₀s).symm
        _ = c x₀ * (∑ x ∈ s.erase x₀, (u.inv * b x) * x) + ∑ x ∈ s.erase x₀, c x * x :=
            congrArg (· + ∑ x ∈ s.erase x₀, c x * x) (congrArg (c x₀ * ·) hx₀_erased)
        _ = (∑ x ∈ s.erase x₀, c x₀ * ((u.inv * b x) * x)) + ∑ x ∈ s.erase x₀, c x * x := by
            rw [Finset.mul_sum]
        _ = ∑ x ∈ s.erase x₀, (c x + c x₀ * (u.inv * b x)) * x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [add_mul, mul_assoc, add_comm]
    have hlt : (s.erase x₀).card < Nat.find hGen_ex := by
      rw [← hs_card]
      exact Finset.card_erase_lt_of_mem hx₀s
    exact Nat.find_min hGen_ex hlt hGen_lt
  have hsplit_A (x : A) : ∃ c : Φ, x - algebraMap Φ A c ∈ J := by
    have hpoly : ∀ n : ℕ, ∀ p : Polynomial Φ, p.natDegree = n → p.Monic →
        Polynomial.aeval x p = 0 → ∃ c : Φ, x - algebraMap Φ A c ∈ J := fun n ↦ by
      induction n with
      | zero =>
        intro p hdeg hmon heval
        have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
        rw [hp1, map_one] at heval
        exact (one_ne_zero heval).elim
      | succ k ih =>
        intro p hdeg hmon heval
        have hp_deg : p.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
        have hq_mon : q.Monic :=
          Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C r) (hq ▸ hmon)
        have hq_deg : q.natDegree = k := by
          have h1 : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_mon.ne_zero]
          rw [hdeg, Polynomial.natDegree_X_sub_C] at h1
          omega
        by_cases hu : IsUnit (x - algebraMap Φ A r)
        · obtain ⟨u, huEq⟩ := hu
          have heval' : (x - algebraMap Φ A r) * Polynomial.aeval x q = 0 := by
            have h := heval
            rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h
            exact h
          have hq0 : Polynomial.aeval x q = 0 := by
            have hmul := congrArg (u.inv * ·) heval'
            rw [← mul_assoc, ← huEq, u.inv_val, one_mul, mul_zero] at hmul
            exact hmul
          exact ih q hq_deg hq_mon hq0
        · exact ⟨r, hu⟩
    have hint : IsIntegral Φ x := Algebra.IsIntegral.isIntegral x
    exact hpoly (minpoly Φ x).natDegree (minpoly Φ x) rfl (minpoly.monic hint) (minpoly.aeval Φ x)
  let I : Submodule L (L ⊗[Φ] A) :=
    Submodule.span L { z : L ⊗[Φ] A | ∃ l : L, ∃ j ∈ J, z = l ⊗ₜ[Φ] j }
  let Ipow (k : ℕ) : Submodule L (L ⊗[Φ] A) :=
    Submodule.span L { z : L ⊗[Φ] A | ∃ l : L, ∃ x ∈ Jpow k, z = l ⊗ₜ[Φ] x }
  have hI_mul (k : ℕ) {z w : L ⊗[Φ] A} (hz : z ∈ I) (hw : w ∈ Ipow k) : z * w ∈ Ipow (k + 1) := by
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
      rw [add_mul]; exact (Ipow (k + 1)).add_mem hu hv) (fun c u _ hu ↦ by
      rw [smul_mul_assoc]; exact (Ipow (k + 1)).smul_mem c hu) hz
    rintro _ ⟨l₁, j, hj, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
      rw [mul_add]; exact (Ipow (k + 1)).add_mem hu hv) (fun c u _ hu ↦ by
      rw [mul_smul_comm]; exact (Ipow (k + 1)).smul_mem c hu) hw
    rintro _ ⟨l₂, x, hx, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.subset_span ⟨l₁ * l₂, j * x, Submodule.subset_span ⟨j, hj, x, hx, rfl⟩, rfl⟩
  have hI_pow_mem (z : L ⊗[Φ] A) (hz : z ∈ I) (k : ℕ) : z ^ k ∈ Ipow k := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact Submodule.subset_span ⟨1, 1, Submodule.mem_top, rfl⟩
    | succ m ih =>
      rw [pow_succ']
      exact hI_mul m hz ih
  have hI_nilp (z : L ⊗[Φ] A) (hz : z ∈ I) : z ^ N = 0 := by
    have hmem : z ^ N ∈ Ipow N := hI_pow_mem z hz N
    have hbot : Ipow N = ⊥ := by
      refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨l, x, hx, rfl⟩
      rw [hJpow_bot, Submodule.mem_bot] at hx
      simp [hx]
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  have hdecomp (w : L ⊗[Φ] A) : ∃ (a : L) (z : L ⊗[Φ] A), z ∈ I ∧ w = (a ⊗ₜ[Φ] (1 : A)) + z := by
    induction w using TensorProduct.inductionOn with
    | tmul l x =>
      obtain ⟨c, hc⟩ := hsplit_A x
      refine ⟨l * algebraMap Φ L c, l ⊗ₜ[Φ] (x - algebraMap Φ A c),
        Submodule.subset_span ⟨l, x - algebraMap Φ A c, hc, rfl⟩, ?_⟩
      have h1 : l ⊗ₜ[Φ] algebraMap Φ A c = (l * algebraMap Φ L c) ⊗ₜ[Φ] (1 : A) := by
        rw [Algebra.algebraMap_eq_smul_one (R := Φ) (A := A), TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
      rw [TensorProduct.tmul_sub, h1, add_sub_cancel]
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨a₁, z₁, hz₁, rfl⟩ := h₁
      obtain ⟨a₂, z₂, hz₂, rfl⟩ := h₂
      refine ⟨a₁ + a₂, z₁ + z₂, I.add_mem hz₁ hz₂, ?_⟩
      rw [TensorProduct.add_tmul]
      abel
  have hNontriv : Nontrivial (L ⊗[Φ] A) := by
    have h10 : (1 : A) ≠ 0 := one_ne_zero
    obtain ⟨f, hf⟩ : ∃ f : A →ₗ[Φ] Φ, f 1 = 1 := by
      obtain ⟨s, hs⟩ := Submodule.exists_isCompl (Submodule.span Φ ({(1 : A)} : Set A))
      let p1 := Submodule.projectionOnto _ s hs
      let e1 := LinearEquiv.toSpanNonzeroSingleton Φ A (1 : A) h10
      refine ⟨e1.symm.toLinearMap.comp p1, ?_⟩
      have hmem : (1 : A) ∈ Submodule.span Φ ({(1 : A)} : Set A) :=
        Submodule.subset_span (Set.mem_singleton 1)
      have hp1 : p1 1 = ⟨1, hmem⟩ := Submodule.projectionOnto_apply_left hs ⟨1, hmem⟩
      change e1.symm (p1 1) = 1
      rw [hp1]
      apply e1.injective
      rw [e1.apply_symm_apply]
      ext; simp [e1]
    let ψ : L ⊗[Φ] A →ₗ[Φ] L :=
      (TensorProduct.rid Φ L).toLinearMap.comp (TensorProduct.map LinearMap.id f)
    refine ⟨⟨(1 : L) ⊗ₜ[Φ] (1 : A), 0, fun h ↦ one_ne_zero (α := L) ?_⟩⟩
    have hψ := congrArg ψ h
    simp [ψ, hf] at hψ
  have hnonunit_mem_I {w : L ⊗[Φ] A} (hw : w ∈ nonunits (L ⊗[Φ] A)) : w ∈ I := by
    obtain ⟨a, z, hzI, rfl⟩ := hdecomp w
    by_cases ha : a = 0
    · simpa [ha] using hzI
    · exfalso
      apply hw
      let y : L ⊗[Φ] A := (-a⁻¹) • z
      have hyI : y ∈ I := I.smul_mem (-a⁻¹) hzI
      have hyN : y ^ N = 0 := hI_nilp y hyI
      have h1y : IsUnit (1 - y) := by
        let inv : L ⊗[Φ] A := ∑ k ∈ Finset.range N, y ^ k
        refine ⟨⟨1 - y, inv, ?_, ?_⟩, rfl⟩
        · have hgeom := mul_geom_sum y N
          rw [hyN, zero_sub] at hgeom
          have : (1 - y) * inv = -(y - 1) * inv := by rw [neg_sub]
          rw [this, neg_mul, hgeom, neg_neg]
        · have hgeom := geom_sum_mul y N
          rw [hyN, zero_sub] at hgeom
          have : inv * (1 - y) = inv * -(y - 1) := by rw [neg_sub]
          rw [this, mul_neg, hgeom, neg_neg]
      have hunit_a : IsUnit (a ⊗ₜ[Φ] (1 : A)) :=
        ⟨⟨a ⊗ₜ[Φ] (1 : A), a⁻¹ ⊗ₜ[Φ] (1 : A), by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ ha, one_mul]; rfl,
          by rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ ha, one_mul]; rfl⟩, rfl⟩
      have heq : a ⊗ₜ[Φ] (1 : A) + z = (a ⊗ₜ[Φ] (1 : A)) * (1 - y) := by
        rw [mul_sub, mul_one]
        have hmul : (a ⊗ₜ[Φ] (1 : A)) * y = -z := by
          simp only [y, mul_smul_comm]
          have hsmul : ∀ u : L ⊗[Φ] A, (a ⊗ₜ[Φ] (1 : A)) * u = a • u := fun u ↦ by
            induction u using TensorProduct.inductionOn with
            | tmul l x =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
                smul_eq_mul]
            | add u₁ u₂ h₁ h₂ => rw [mul_add, smul_add, h₁, h₂]
          rw [hsmul, smul_smul, neg_mul, inv_mul_cancel₀ ha, neg_one_smul]
        rw [hmul, sub_neg_eq_add]
      rw [heq]
      exact hunit_a.mul h1y
  have hI_nonunit {z : L ⊗[Φ] A} (hz : z ∈ I) : z ∈ nonunits (L ⊗[Φ] A) := by
    intro hu
    have hpow : IsUnit (z ^ N) := hu.pow N
    rw [hI_nilp z hz] at hpow
    exact zero_ne_one (isUnit_zero_iff.mp hpow)
  exact IsLocalRing.of_nonunits_add fun {x y} hx hy ↦
    hI_nonunit (I.add_mem (hnonunit_mem_I hx) (hnonunit_mem_I hy))

private lemma isLocalRing_of_ringEquiv {R S : Type*} [Semiring R] [Semiring S] [IsLocalRing R]
    (e : R ≃+* S) : IsLocalRing S := by
  have _ : Nontrivial S := e.symm.toEquiv.nontrivial
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy ↦ ?_
  intro hxy
  have hx' : e.symm x ∈ nonunits R := fun hu ↦ hx (by simpa using hu.map e.toMonoidHom)
  have hy' : e.symm y ∈ nonunits R := fun hu ↦ hy (by simpa using hu.map e.toMonoidHom)
  have hxy' : IsUnit (e.symm x + e.symm y) := by
    rw [← map_add]; exact hxy.map e.symm.toMonoidHom
  exact IsLocalRing.nonunits_add hx' hy' hxy'

/-- **Remark 4 (indecomposable case)** of Harris (`arXiv:2501.17197v5`): every finite-dimensional
indecomposable `ΦG`-module over an algebraically closed field `Φ` is absolutely indecomposable
(remains indecomposable after base change to any field extension `L / Φ`). -/
theorem remark4_absolutely_indecomposable {Φ L G : Type u} [Field Φ] [IsAlgClosed Φ] [Field L]
    [Group G] [Finite G] [Algebra Φ L] (M : Rep.{u} Φ G) [Module.Finite Φ M]
    (hM : Indecomposable M) :
    Indecomposable ((repBaseChange L).obj M) := by
  have _ : IsLocalRing (End M) := (Rep.indecomposable_iff_isLocalRing_end_of_field M).mp hM
  let A := Representation.IntertwiningMap M.ρ M.ρ
  let B := Module.End (MonoidAlgebra Φ G) M.ρ.asModule
  let eEndB : End M ≃+* B := Rep.endRingEquivAsModuleEnd M
  let eAB : A ≃ₐ[Φ] B := Representation.IntertwiningMap.equivAlgEnd M.ρ
  have _ : IsLocalRing B := isLocalRing_of_ringEquiv eEndB
  have _ : Module.Finite Φ B := by
    let emb : B →ₗ[Φ] (M.V →ₗ[Φ] M.V) :=
      { toFun := fun f ↦ (eAB.symm f).toLinearMap
        map_add' := fun f g ↦ by rw [map_add]; rfl
        map_smul' := fun c f ↦ by rw [map_smul]; rfl }
    have hemb : Function.Injective emb := fun f g h ↦
      eAB.symm.injective (Representation.IntertwiningMap.ext h)
    exact Module.Finite.of_injective emb hemb
  have _ : IsLocalRing (L ⊗[Φ] B) :=
    isLocalRing_tensorProduct_of_isLocalRing_of_isAlgClosed (Φ := Φ) (L := L) (A := B)
  let eBA_ten : (L ⊗[Φ] B) ≃ₗ[Φ] (L ⊗[Φ] A) :=
    TensorProduct.congr (LinearEquiv.refl Φ L) eAB.symm.toLinearEquiv
  let eBC := M.ρ.intertwiningMapBaseChangeEquiv (L := L) M.ρ
  let eAdd : (L ⊗[Φ] B) ≃+
      Representation.IntertwiningMap (Representation.baseChange L M.ρ)
        (Representation.baseChange L M.ρ) :=
    eBA_ten.toAddEquiv.trans eBC.toAddEquiv
  have heAdd_tmul (a : L) (b : B) : eAdd (a ⊗ₜ[Φ] b) = eBC (a ⊗ₜ[Φ] eAB.symm b) := rfl
  let eRing : (L ⊗[Φ] B) ≃+*
      Representation.IntertwiningMap (Representation.baseChange L M.ρ)
        (Representation.baseChange L M.ρ) :=
    { eAdd with
      map_mul' := fun x y ↦ by
        change eAdd (x * y) = eAdd x * eAdd y
        induction x using TensorProduct.inductionOn with
        | tmul a₁ b₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul a₂ b₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, heAdd_tmul, heAdd_tmul, heAdd_tmul, map_mul,
              Representation.intertwiningMapBaseChangeEquiv_tmul,
              Representation.intertwiningMapBaseChangeEquiv_tmul,
              Representation.intertwiningMapBaseChangeEquiv_tmul]
            have hcomp : (eAB.symm b₁ * eAB.symm b₂).baseChange L =
                (eAB.symm b₁).baseChange L * (eAB.symm b₂).baseChange L :=
              Representation.IntertwiningMap.baseChange_comp (eAB.symm b₁) (eAB.symm b₂) L
            rw [hcomp, ← smul_mul_smul_comm]
          | add y₁ y₂ h₁ h₂ =>
            rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
        | add x₁ x₂ h₁ h₂ =>
          rw [add_mul, map_add, map_add, add_mul, h₁, h₂] }
  let eEndBC : Representation.IntertwiningMap (Representation.baseChange L M.ρ)
      (Representation.baseChange L M.ρ) ≃+* End ((repBaseChange L).obj M) :=
    { toFun := fun φ ↦ End.of (Rep.ofHom (X := (repBaseChange L).obj M)
        (Y := (repBaseChange L).obj M) φ)
      invFun := fun f : End ((repBaseChange L).obj M) ↦ f.asHom.hom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have _ : IsLocalRing (End ((repBaseChange L).obj M)) :=
    isLocalRing_of_ringEquiv (eRing.trans eEndBC)
  exact (Rep.indecomposable_iff_isLocalRing_end_of_field
    ((repBaseChange L).obj M)).mpr inferInstance

end Remark4

/-! ### Top-subfield descent helpers (`⊤ : Subfield Φ` vs `Φ`) -/

section TopSubfieldDescent

variable {Φ G : Type u} [Field Φ] [Group G]

/-- `Φ` is 1-dimensional (hence finite-dimensional) over `⊤ : Subfield Φ`. -/
theorem finiteDimensional_top_self : FiniteDimensional (⊤ : Subfield Φ) Φ := by
  let e : (⊤ : Subfield Φ) ≃ₗ[(⊤ : Subfield Φ)] Φ :=
    { toFun := fun x ↦ (x : Φ)
      invFun := fun x ↦ ⟨x, Subfield.mem_top x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.equiv e

/-- For any `M : Rep Φ G`, base-changing `Res_⊤^Φ(M)` back to `Φ` recovers `M`. -/
def repBaseChangeRestrictScalarsTopIso (M : Rep.{u} Φ G) :
    (repBaseChange Φ).obj ((repRestrictScalars (⊤ : Subfield Φ)).obj M) ≅ M := by
  let fwdBase : (Φ ⊗[(⊤ : Subfield Φ)] ResCarrier (⊤ : Subfield Φ) Φ M.V) →ₗ[(⊤ : Subfield Φ)]
      M.V :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun (x : ResCarrier (⊤ : Subfield Φ) Φ M.V) ↦ a • x.val
            map_add' := fun x y ↦ smul_add a x.val y.val
            map_smul' := fun c x ↦ by
              change a • ((c : Φ) • x.val) = (c : Φ) • (a • x.val)
              rw [smul_smul, smul_smul, mul_comm] }
        map_add' := fun a b ↦ LinearMap.ext fun x ↦ add_smul a b x.val
        map_smul' := fun c a ↦ LinearMap.ext fun x ↦ by
          change ((c : Φ) * a) • x.val = (c : Φ) • (a • x.val)
          rw [mul_smul] }
  let fwdLin : (Φ ⊗[(⊤ : Subfield Φ)] ResCarrier (⊤ : Subfield Φ) Φ M.V) →ₗ[Φ] M.V :=
    { toFun := fwdBase
      map_add' := fwdBase.map_add'
      map_smul' := fun c z ↦ by
        change fwdBase (c • z) = c • fwdBase z
        induction z using TensorProduct.inductionOn with
        | tmul a x =>
          change (c * a) • x.val = c • (a • x.val)
          rw [mul_smul]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
  let invLin : M.V →ₗ[Φ] (Φ ⊗[(⊤ : Subfield Φ)] ResCarrier (⊤ : Subfield Φ) Φ M.V) :=
    { toFun := fun v ↦ (1 : Φ) ⊗ₜ[(⊤ : Subfield Φ)] (⟨v⟩ : ResCarrier (⊤ : Subfield Φ) Φ M.V)
      map_add' := fun v₁ v₂ ↦
        TensorProduct.tmul_add (1 : Φ) (⟨v₁⟩ : ResCarrier (⊤ : Subfield Φ) Φ M.V) ⟨v₂⟩
      map_smul' := fun c v ↦ by
        have h1 : (⟨c • v⟩ : ResCarrier (⊤ : Subfield Φ) Φ M.V) =
            (⟨c, Subfield.mem_top c⟩ : (⊤ : Subfield Φ)) •
              (⟨v⟩ : ResCarrier (⊤ : Subfield Φ) Φ M.V) := rfl
        rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
        change (c * 1) ⊗ₜ[(⊤ : Subfield Φ)] _ = (c • (1 : Φ)) ⊗ₜ[(⊤ : Subfield Φ)] _
        simp }
  have hleft : ∀ z, invLin (fwdLin z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      change (1 : Φ) ⊗ₜ[(⊤ : Subfield Φ)] (⟨a • x.val⟩ : ResCarrier (⊤ : Subfield Φ) Φ M.V) =
        a ⊗ₜ[(⊤ : Subfield Φ)] x
      have h1 : (⟨a • x.val⟩ : ResCarrier (⊤ : Subfield Φ) Φ M.V) =
          (⟨a, Subfield.mem_top a⟩ : (⊤ : Subfield Φ)) • x := rfl
      rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      change (a * 1) ⊗ₜ[(⊤ : Subfield Φ)] x = a ⊗ₜ[(⊤ : Subfield Φ)] x
      rw [mul_one]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hright : ∀ v, fwdLin (invLin v) = v := fun v ↦ by
    change (1 : Φ) • v = v
    rw [one_smul]
  exact Rep.mkIso
    { toLinearEquiv := LinearEquiv.ofLinearMap fwdLin invLin (LinearMap.ext hright)
        (LinearMap.ext hleft)
      isIntertwining' := fun g ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul a x =>
          change fwdLin ((Representation.baseChange Φ
            ((repRestrictScalars (⊤ : Subfield Φ)).obj M).ρ g) (a ⊗ₜ[(⊤ : Subfield Φ)] x)) =
            M.ρ g (fwdLin (a ⊗ₜ[(⊤ : Subfield Φ)] x))
          rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]
          change a • M.ρ g x.val = M.ρ g (a • x.val)
          rw [map_smul]
        | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }

/-- For any subfield `K ≤ Φ` and `V : Rep K G`, restricting `Φ ⊗[K] V` to `⊤ : Subfield Φ` yields
`(⊤ : Subfield Φ) ⊗[K] V`. -/
def repRestrictScalarsBaseChangeTopIso (K : Subfield Φ) (V : Rep.{u} K G) :
    let _ : Algebra K (⊤ : Subfield Φ) := (Subfield.inclusion le_top).toAlgebra
    (repBaseChange (⊤ : Subfield Φ)).obj V ≅
      (repRestrictScalars (⊤ : Subfield Φ)).obj ((repBaseChange Φ).obj V) := by
  let _ : Algebra K (⊤ : Subfield Φ) := (Subfield.inclusion le_top).toAlgebra
  let eRing : (⊤ : Subfield Φ) ≃ₐ[K] Φ :=
    { Subfield.topEquiv with commutes' := fun _ ↦ rfl }
  let eLin : ((⊤ : Subfield Φ) ⊗[K] V.V) ≃ₗ[K] (Φ ⊗[K] V.V) :=
    TensorProduct.congr eRing.toLinearEquiv (LinearEquiv.refl K V.V)
  exact Rep.mkIso
    { toFun := fun x ↦ (⟨eLin x⟩ : ResCarrier (⊤ : Subfield Φ) Φ (Φ ⊗[K] V.V))
      invFun := fun x ↦ eLin.symm x.val
      left_inv := fun x ↦ eLin.left_inv x
      right_inv := fun x ↦ ResCarrier.ext (eLin.right_inv x.val)
      map_add' := fun x y ↦ ResCarrier.ext (eLin.map_add' x y)
      map_smul' := fun c x ↦ ResCarrier.ext (by
        change eLin (c • x) = (c : Φ) • eLin x
        induction x using TensorProduct.inductionOn with
        | tmul a v =>
          change eLin ((c * a) ⊗ₜ[K] v) = (c : Φ) • eLin (a ⊗ₜ[K] v)
          rfl
        | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂])
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ ResCarrier.ext (by
        change eLin ((Representation.baseChange (⊤ : Subfield Φ) V.ρ g) x) =
          (Representation.baseChange Φ V.ρ g) (eLin x)
        induction x using TensorProduct.inductionOn with
        | tmul a v =>
          rw [Representation.baseChange_apply, LinearMap.baseChange_tmul,
            Representation.baseChange_apply]
          change (a : Φ) ⊗ₜ[K] V.ρ g v = (V.ρ g).baseChange Φ ((a : Φ) ⊗ₜ[K] v)
          rw [LinearMap.baseChange_tmul]
        | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]) }

/-- Finite-subfield descent directly for `Y : ITI Φ G` with Green vertex `Q`. -/
theorem exists_finite_subfield_descent_full [Finite G] (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (Y : ITI Φ G) {Q : Subgroup G}
    (hQ : Y.IsGreenVertex Q) :
    ∃ (K : Subfield Φ) (V : ITI K G),
      Finite K ∧ V.IsGreenVertex Q ∧ Nonempty ((repBaseChange Φ).obj V.rep ≅ Y.rep) := by
  have _ : FiniteDimensional (⊤ : Subfield Φ) Φ := finiteDimensional_top_self
  let Ytop : Rep.{u} (⊤ : Subfield Φ) G := (repRestrictScalars (⊤ : Subfield Φ)).obj Y.rep
  have hIndTop : Indecomposable Ytop :=
    indecomposable_of_indecomposable_repBaseChange
      (Y.indecomposable_rep.of_iso (repBaseChangeRestrictScalarsTopIso Y.rep).symm)
  have hQTop : Ytop.IsGreenVertex Q := by
    have hrel (H : Subgroup G) : Ytop.IsRelProjective H ↔ Y.rep.IsRelProjective H :=
      ⟨fun h ↦ (isRelProjective_repBaseChange h).of_iso (repBaseChangeRestrictScalarsTopIso Y.rep),
       fun h ↦ isRelProjective_repRestrictScalars h⟩
    refine ⟨hIndTop, (hrel Q).mpr hQ.isRelProjective, fun P hP hPQ ↦ ?_⟩
    exact (hQ.eq_of_le_of_isRelProjective hPQ ((hrel P).mp hP)).ge
  obtain ⟨K, _, hK_fin, V_rep, hV_fin, hV_vtx, ⟨eTop⟩⟩ :=
    theorem2_finite_field_descent_rep p (⊤ : Subfield Φ) Ytop Q hQTop
  let _ : Algebra K (⊤ : Subfield Φ) := (Subfield.inclusion le_top).toAlgebra
  have _ : IsScalarTower K (⊤ : Subfield Φ) Φ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let V : ITI K G := ITI.mk V_rep hV_vtx.indecomposable
  obtain ⟨eV⟩ := ITI.rep_iso_of_mk hV_vtx.indecomposable
  let eFull : (repBaseChange Φ).obj V.rep ≅ Y.rep :=
    (repBaseChangeCompIso V.rep).symm ≪≫
      (repBaseChange Φ).mapIso ((repBaseChange (⊤ : Subfield Φ)).mapIso eV ≪≫ eTop) ≪≫
      repBaseChangeRestrictScalarsTopIso Y.rep
  exact ⟨K, V, hK_fin, (ITI.isGreenVertex_mk_iff _).mpr hV_vtx, ⟨eFull⟩⟩

/-- Finite-subfield descent of isomorphisms directly over `Φ`. -/
theorem exists_finite_subfield_iso_descent_full (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (K₁ K₂ : Subfield Φ) [Finite K₁] [Finite K₂]
    (V₁ : Rep.{u} K₁ G) [Module.Finite K₁ V₁] (V₂ : Rep.{u} K₂ G) [Module.Finite K₂ V₂]
    (he : Nonempty ((repBaseChange Φ).obj V₁ ≅ (repBaseChange Φ).obj V₂)) :
    ∃ (M : Subfield Φ) (h₁M : K₁ ≤ M) (h₂M : K₂ ≤ M), Finite M ∧
      let _ : Algebra K₁ M := (Subfield.inclusion h₁M).toAlgebra
      let _ : Algebra K₂ M := (Subfield.inclusion h₂M).toAlgebra
      Nonempty ((repBaseChange M).obj V₁ ≅ (repBaseChange M).obj V₂) := by
  obtain ⟨e⟩ := he
  let _ : Algebra K₁ (⊤ : Subfield Φ) := (Subfield.inclusion le_top).toAlgebra
  let _ : Algebra K₂ (⊤ : Subfield Φ) := (Subfield.inclusion le_top).toAlgebra
  let eTop : (repBaseChange (⊤ : Subfield Φ)).obj V₁ ≅ (repBaseChange (⊤ : Subfield Φ)).obj V₂ :=
    repRestrictScalarsBaseChangeTopIso K₁ V₁ ≪≫
      (repRestrictScalars (⊤ : Subfield Φ)).mapIso e ≪≫
      (repRestrictScalarsBaseChangeTopIso K₂ V₂).symm
  obtain ⟨M, h₁M, h₂M, _, hM_fin, hIsoM⟩ :=
    exists_finite_subfield_iso_descent p K₁ K₂ (⊤ : Subfield Φ) le_top le_top V₁ V₂ ⟨eTop⟩
  exact ⟨M, h₁M, h₂M, hM_fin, hIsoM⟩

end TopSubfieldDescent

end

end Papers.arxiv_2501_17197

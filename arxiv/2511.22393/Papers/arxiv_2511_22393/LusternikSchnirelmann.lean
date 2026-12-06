module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Haddad, C. Hugo Jiménez, Rafael
   Villa, "Centroids of sections of convex bodies and Lusternik-Schnirelmann category",
   arXiv:2511.22393 (v1), https://arxiv.org/abs/2511.22393v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22393.Defs

import PaperLib.Topology.BorsukUlam.ClassicalLevel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Lusternik–Schnirelmann Critical-Point Multiplicity for Even `C^1` Sphere Functions

This module proves the Lusternik–Schnirelmann multiplicity theorem under standard Lean axioms for
even `C^1` real-valued functions on the unit Euclidean sphere `S^{n-1} ⊆ ℝⁿ`, following the
Rabinowitz–Krasnoselskii minimax framework cited in Julian Haddad, C. Hugo Jiménez, and Rafael
Villa, *"Centroids of sections of convex bodies and Lusternik-Schnirelmann category"*
(`arXiv:2511.22393v1`).

Specifically, combining the Dai–Lam classical level evaluation on antipodal spheres
(`classicalLevel_antipodalSphere`) with an explicit one-step Riemannian gradient descent map on
`S^{n-1}` and minimax critical values over closed symmetric subsets lacking odd nonvanishing maps to
`ℝʲ`, we establish that every even `C^1` function `f : S^{n-1} → ℝ` possesses at least `n` distinct
antipodal pairs `{x_i, -x_i}` of critical points on `S^{n-1}`.

## Main declarations

* `IsSphereC1.continuous`: every `C^1` function on `S^{n-1}` is continuous.
* `lusternik_schnirelmann_even_c1_sphere_non_antipodal`: existence of `n` pairwise non-equal and
  non-antipodal critical points `x_0, ..., x_{n-1} ∈ S^{n-1}` (with `-x_i` also critical) for any
  even `C^1` function `f : S^{n-1} → ℝ`.
* `lusternik_schnirelmann_even_c1_sphere`: existence of `n` distinct antipodal pairs `{x_i, -x_i}`
  of critical points on `S^{n-1}` for any even `C^1` function `f : S^{n-1} → ℝ`.

## Source correspondence

* Section 1 (`main_2.tex`, lines 156–168, Theorem 7): Lusternik–Schnirelmann theorem for even `C^1`
  functions on `S^{n-1}` (Rabinowitz, *Rocky Mountain J. Math.* **3** (1973), 161–202).
-/

public section

open Metric Set Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2511_22393

/-! ### Continuity of `C^1` sphere functions and antipodal pair distinctness -/

/-- Every `C^1` function on the unit Euclidean sphere `S^{n-1}` is continuous. -/
theorem IsSphereC1.continuous {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : IsSphereC1 f) :
    Continuous f := by
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      radialSphereExtend f x :=
    hf.contDiffOn_radialSphereExtend.continuousOn.comp_continuous continuous_subtype_val
      fun x h0 ↦ by
        rw [mem_singleton_iff] at h0
        have hx_norm := mem_sphere_zero_iff_norm.mp x.2
        simp [h0] at hx_norm
  exact hc.congr fun x ↦ radialSphereExtend_coe f x

private theorem pair_neg_ne_of_ne_of_ne_neg {E : Type*} [Neg E] {u v : E}
    (huv : u ≠ v) (huv_neg : u ≠ -v) : ({u, -u} : Set E) ≠ {v, -v} := by
  intro heq
  have hu_mem : u ∈ ({v, -v} : Set E) := heq ▸ mem_insert u {-u}
  rcases mem_insert_iff.mp hu_mem with rfl | hu_neg
  · exact huv rfl
  · exact huv_neg (mem_singleton_iff.mp hu_neg)

/-! ### Global odd-nonvanishing index on sphere subsets -/

private def HasOddNonvanishing {n : ℕ}
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (k : ℕ) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k),
    Continuous φ ∧ (∀ y, φ (-y) = -φ y) ∧
      ∀ x ∈ A, φ (x : EuclideanSpace ℝ (Fin n)) ≠ 0

private theorem hasOddNonvanishing_zero_iff {n : ℕ}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} :
    HasOddNonvanishing A 0 ↔ A = ∅ := by
  refine ⟨fun ⟨φ, _, _, hφ⟩ ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hφ x hx (Subsingleton.elim _ _), fun hA ↦ ?_⟩
  subst hA
  exact ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by simp, fun _ hx ↦ False.elim hx⟩

private theorem HasOddNonvanishing.mono_set {n k : ℕ}
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hBA : B ⊆ A)
    (hA : HasOddNonvanishing A k) : HasOddNonvanishing B k := by
  obtain ⟨φ, hφ_cont, hφ_odd, hφ_ne⟩ := hA
  exact ⟨φ, hφ_cont, hφ_odd, fun x hx ↦ hφ_ne x (hBA hx)⟩

private theorem HasOddNonvanishing.mono_nat {n k l : ℕ}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hkl : k ≤ l)
    (hA : HasOddNonvanishing A k) : HasOddNonvanishing A l := by
  obtain ⟨φ, hφ_cont, hφ_odd, hφ_ne⟩ := hA
  let pad : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l) := fun z ↦
    WithLp.toLp 2 fun i : Fin l ↦ if hi : i.1 < k then z.ofLp ⟨i.1, hi⟩ else 0
  have hpad_cont : Continuous pad := by
    rw [← (EuclideanSpace.equiv (Fin l) ℝ).comp_continuous_iff, continuous_pi_iff]
    intro i
    change Continuous fun z : EuclideanSpace ℝ (Fin k) ↦
      if hi : i.1 < k then z.ofLp ⟨i.1, hi⟩ else 0
    split_ifs with hi
    · exact (EuclideanSpace.proj (⟨i.1, hi⟩ : Fin k)).continuous
    · exact continuous_const
  refine ⟨pad ∘ φ, hpad_cont.comp hφ_cont, fun y ↦ ?_, fun x hx h0 ↦ ?_⟩
  · ext i
    simp only [Function.comp_apply, PiLp.neg_apply]
    change (if hi : i.1 < k then (φ (-y)).ofLp ⟨i.1, hi⟩ else 0) =
      -(if hi : i.1 < k then (φ y).ofLp ⟨i.1, hi⟩ else 0)
    split_ifs with hi
    · rw [hφ_odd]; rfl
    · simp
  · apply hφ_ne x hx
    ext j
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin l) ↦ w.ofLp ⟨j.1, j.2.trans_le hkl⟩) h0
    simpa [pad, j.2] using hj

private theorem not_hasOddNonvanishing_univ (m : ℕ) :
    ¬ HasOddNonvanishing (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro h0
    have hemp := hasOddNonvanishing_zero_iff.mp h0
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    exact absurd (mem_univ e₀) (by simp [hemp])
  · rintro ⟨φ, hφ_cont, hφ_odd, hφ_ne⟩
    have hne_val : ∀ x : AntipodalSphere (m + 1), φ x.1 ≠ 0 :=
      fun x ↦ hφ_ne ⟨x.1, x.2⟩ (mem_univ _)
    let ψ : AntipodalSphere (m + 1) → AntipodalSphere m := fun x ↦
      ⟨‖φ x.1‖⁻¹ • φ x.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne_val x))]⟩
    have hφ_comp : Continuous fun x : AntipodalSphere (m + 1) ↦ φ x.1 :=
      hφ_cont.comp AntipodalSphere.continuous_val
    have hψ_cont : Continuous ψ :=
      Continuous.subtype_mk
        ((hφ_comp.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hne_val x)).smul hφ_comp) _
    have hψ_smul : ∀ (g : Multiplicative (ZMod 2)) (x : AntipodalSphere (m + 1)),
        ψ (g • x) = g • ψ x := by
      intro g x
      rcases eq_or_ne g 1 with rfl | hg
      · simp
      · apply AntipodalSphere.ext
        intro i
        have hgx : (g • x).1 = -x.1 := by
          rw [AntipodalSphere.val_smul, SignCharacter.zmod2Sign_of_ne_one hg, neg_one_smul]
        have hgy : (g • ψ x).1 = -(ψ x).1 := by
          rw [AntipodalSphere.val_smul, SignCharacter.zmod2Sign_of_ne_one hg, neg_one_smul]
        change (ψ (g • x)).1 i = (g • ψ x).1 i
        rw [hgy]
        simp only [ψ, hgx, hφ_odd, norm_neg, smul_neg]
    let F : EquivariantMap (Multiplicative (ZMod 2))
        (AntipodalSphere (m + 1)) (AntipodalSphere m) := ⟨⟨ψ, hψ_cont⟩, hψ_smul⟩
    have hle : classicalLevel (AntipodalSphere (m + 1)) ≤ (m : EReal) :=
      (classicalLevel_le_natCast_iff (AntipodalSphere (m + 1)) hm).mpr ⟨F⟩
    rw [classicalLevel_antipodalSphere m] at hle
    have hnat : m + 1 ≤ m := Nat.cast_le.mp hle
    omega

private theorem HasOddNonvanishing.union_add {n k l : ℕ}
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA : HasOddNonvanishing A k) (hB : HasOddNonvanishing B l) :
    HasOddNonvanishing (A ∪ B) (k + l) := by
  obtain ⟨φA, hφA_cont, hφA_odd, hφA_ne⟩ := hA
  obtain ⟨φB, hφB_cont, hφB_odd, hφB_ne⟩ := hB
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (k + l)) := fun y ↦
    WithLp.toLp 2 (Fin.addCases (fun i ↦ (φA y).ofLp i) (fun j ↦ (φB y).ofLp j))
  have hφ_cont : Continuous φ := by
    rw [← (EuclideanSpace.equiv (Fin (k + l)) ℝ).comp_continuous_iff, continuous_pi_iff]
    intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · have h_eq : (fun y ↦ ((EuclideanSpace.equiv (Fin (k + l)) ℝ) ∘ φ) y (Fin.castAdd l i₁)) =
          fun y ↦ (φA y).ofLp i₁ := funext fun y ↦ by simp [φ]
      rw [h_eq]
      exact (EuclideanSpace.proj i₁).continuous.comp hφA_cont
    · have h_eq : (fun y ↦ ((EuclideanSpace.equiv (Fin (k + l)) ℝ) ∘ φ) y (Fin.natAdd k i₂)) =
          fun y ↦ (φB y).ofLp i₂ := funext fun y ↦ by simp [φ]
      rw [h_eq]
      exact (EuclideanSpace.proj i₂).continuous.comp hφB_cont
  refine ⟨φ, hφ_cont, fun y ↦ ?_, ?_⟩
  · ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · change (φ (-y)).ofLp (Fin.castAdd l i₁) = -((φ y).ofLp (Fin.castAdd l i₁))
      simp [φ, hφA_odd]
    · change (φ (-y)).ofLp (Fin.natAdd k i₂) = -((φ y).ofLp (Fin.natAdd k i₂))
      simp [φ, hφB_odd]
  · rintro x (hxA | hxB) h0
    · apply hφA_ne x hxA
      ext i
      have hi := congrArg (fun w : EuclideanSpace ℝ (Fin (k + l)) ↦ w.ofLp (Fin.castAdd l i)) h0
      simpa [φ] using hi
    · apply hφB_ne x hxB
      ext j
      have hj := congrArg (fun w : EuclideanSpace ℝ (Fin (k + l)) ↦ w.ofLp (Fin.natAdd k j)) h0
      simpa [φ] using hj

private theorem exists_inner_ne_zero_of_finset {n : ℕ}
    (F : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ∃ u : EuclideanSpace ℝ (Fin n), ∀ x ∈ F, ⟪u, (x : EuclideanSpace ℝ (Fin n))⟫ ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hua : ⟪u, (a : EuclideanSpace ℝ (Fin n))⟫ = 0
    · have ha_norm : ‖(a : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
      let B : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Set ℝ := fun x ↦
        {t : ℝ | ⟪u + t • (a : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫ = 0}
      have hB_fin : ∀ x ∈ (s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)), (B x).Finite :=
        fun x hx ↦ by
          refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
          simp only [B, Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ht₁ ht₂
          by_cases hax : ⟪(a : EuclideanSpace ℝ (Fin n)), (x : EuclideanSpace ℝ (Fin n))⟫ = 0
          · rw [hax, mul_zero, add_zero] at ht₁
            exact False.elim (hu x (Finset.mem_coe.mp hx) ht₁)
          · exact mul_right_cancel₀ hax (by linarith)
      let Bad : Set ℝ :=
        insert 0 (⋃ x ∈ (s : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)), B x)
      have hBad_fin : Bad.Finite := (s.finite_toSet.biUnion hB_fin).insert 0
      obtain ⟨t, ht⟩ := hBad_fin.infinite_compl.nonempty
      rw [mem_compl_iff, mem_insert_iff, mem_iUnion₂] at ht
      push Not at ht
      refine ⟨u + t • (a : EuclideanSpace ℝ (Fin n)), fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rw [inner_add_left, hua, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
          ha_norm]
        simpa using ht.1
      · exact ht.2 x (Finset.mem_coe.mpr hxs)
    · refine ⟨u, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hua
      · exact hu x hxs

private theorem hasOddNonvanishing_one_of_finite {n : ℕ}
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hK : K.Finite) :
    HasOddNonvanishing K 1 := by
  obtain ⟨u, hu⟩ := exists_inner_ne_zero_of_finset hK.toFinset
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1) := fun y ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪u, y⟫
  have hφ_cont : Continuous φ := by
    rw [← (EuclideanSpace.equiv (Fin 1) ℝ).comp_continuous_iff, continuous_pi_iff]
    intro _
    exact continuous_const.inner continuous_id
  refine ⟨φ, hφ_cont, fun y ↦ ?_, fun x hx h0 ↦ ?_⟩
  · ext i
    simp [φ, inner_neg_right]
  · exact hu x (hK.mem_toFinset.mpr hx)
      (congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) h0)

private theorem HasOddNonvanishing.preimage_odd {n k : ℕ}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hη_cont : Continuous η) (hη_odd : ∀ x, η (-x) = -η x)
    (himg : HasOddNonvanishing (η '' A) k) :
    HasOddNonvanishing A k := by
  obtain ⟨φ, hφ_cont, hφ_odd, hφ_ne⟩ := himg
  let η_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    @dite _ (y = 0) (Classical.dec _) (fun _ ↦ 0) fun hy ↦
      ‖y‖ • (η ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ : EuclideanSpace ℝ (Fin n))
  have hη_zero : η_ext 0 = 0 := by
    dsimp [η_ext]; split_ifs with h
    · rfl
    · exact absurd rfl h
  have hη_ne : ∀ {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0),
      η_ext y = ‖y‖ • (η ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ : EuclideanSpace ℝ (Fin n)) := by
    intro y hy; dsimp [η_ext]; split_ifs with h
    · exact absurd h hy
    · rfl
  have hη_norm : ∀ y, ‖η_ext y‖ = ‖y‖ := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy, hη_zero]
    · rw [hη_ne hy, norm_smul, Real.norm_of_nonneg (norm_nonneg y),
        mem_sphere_zero_iff_norm.mp (η _).2, mul_one]
  have hη_coe : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      η_ext x = (η x : EuclideanSpace ℝ (Fin n)) := fun x ↦ by
    have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hx_ne : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have hx_pt : (⟨‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ • (x : EuclideanSpace ℝ (Fin n)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = x := by
      apply Subtype.ext; simp [hx_norm]
    rw [hη_ne hx_ne, hx_pt, hx_norm, one_smul]
  have hη_ext_odd : ∀ y, η_ext (-y) = -η_ext y := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy, hη_zero]
    · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
      let z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
      have hz_neg : (⟨‖-y‖⁻¹ • -y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hny)]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = -z := by
        apply Subtype.ext; simp [z, norm_neg, smul_neg]
      have hz_pos : (⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = z := rfl
      rw [hη_ne hny, hη_ne hy, hz_neg, hz_pos, norm_neg, hη_odd z, coe_neg_sphere, smul_neg]
  have hη_on : ContinuousOn η_ext ({0}ᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ν : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) →
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y ↦
      ⟨‖y.1‖⁻¹ • y.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩
    have hν_cont : Continuous ν :=
      Continuous.subtype_mk
        ((continuous_subtype_val.norm.inv₀ fun y ↦ norm_ne_zero_iff.mpr y.2).smul
          continuous_subtype_val) _
    have h_eq : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))).domRestrict η_ext =
        fun y ↦ ‖y.1‖ • (η (ν y) : EuclideanSpace ℝ (Fin n)) :=
      funext fun y ↦ hη_ne y.2
    rw [h_eq]
    exact continuous_subtype_val.norm.smul (continuous_subtype_val.comp (hη_cont.comp hν_cont))
  have hη_ext_cont : Continuous η_ext := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ = 0
    · subst hy₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      simpa [hη_zero, dist_zero_right, hη_norm] using hy
    · exact (hη_on y₀ hy₀).continuousAt (isOpen_compl_singleton.mem_nhds hy₀)
  refine ⟨φ ∘ η_ext, hφ_cont.comp hη_ext_cont, fun y ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Function.comp_apply, hη_ext_odd, hφ_odd]
  · simp only [Function.comp_apply, hη_coe]
    exact hφ_ne (η x) (mem_image_of_mem η hx)

/-! ### Explicit one-step spherical gradient descent -/

private theorem norm_sq_sub_smul_sphereGradient {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (τ : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x‖ ^ 2 =
      1 + τ ^ 2 * ‖sphereGradient f x‖ ^ 2 := by
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [norm_sub_sq_real, hx_norm, inner_smul_right, inner_sphereGradient_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem one_le_norm_sub_smul_sphereGradient {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (τ : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 ≤ ‖(x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x‖ := by
  have hsq := norm_sq_sub_smul_sphereGradient f τ x
  have hpos : 0 ≤ τ ^ 2 * ‖sphereGradient f x‖ ^ 2 := by positivity
  have hnonneg : 0 ≤ ‖(x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x‖ := norm_nonneg _
  nlinarith

private noncomputable def sphereDescentStep {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (τ : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  let w : EuclideanSpace ℝ (Fin n) := (x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x
  have hw : ‖w‖ ≠ 0 := by linarith [one_le_norm_sub_smul_sphereGradient f τ x]
  ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hw]⟩

private theorem continuous_sphereDescentStep {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf_c1 : IsSphereC1 f) (τ : ℝ) :
    Continuous (sphereDescentStep f τ) := by
  let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x
  have hw_cont : Continuous w :=
    continuous_subtype_val.sub ((continuous_const (y := τ)).smul hf_c1.continuous_sphereGradient)
  have hw_ne : ∀ x, ‖w x‖ ≠ 0 := fun x ↦ by
    linarith [one_le_norm_sub_smul_sphereGradient f τ x]
  exact Continuous.subtype_mk ((hw_cont.norm.inv₀ hw_ne).smul hw_cont) _

private theorem sphereDescentStep_neg {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_even : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-x) = f x)
    (τ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereDescentStep f τ (-x) = -sphereDescentStep f τ x := by
  apply Subtype.ext
  have hw : -(x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f (-x) =
      -((x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x) := by
    rw [sphereGradient_neg_of_even hf_even x, smul_neg, sub_neg_eq_add]
    abel
  change ‖((-x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) -
      τ • sphereGradient f (-x)‖⁻¹ •
    (((-x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) -
      τ • sphereGradient f (-x)) =
    -(‖(x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x‖⁻¹ •
      ((x : EuclideanSpace ℝ (Fin n)) - τ • sphereGradient f x))
  rw [coe_neg_sphere, hw, norm_neg, smul_neg]

private theorem norm_sphereDescentStep_sub_le {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n)) -
        (x : EuclideanSpace ℝ (Fin n))‖ ≤ τ * ‖sphereGradient f x‖ := by
  let v := sphereGradient f x
  let w := (x : EuclideanSpace ℝ (Fin n)) - τ • v
  let r := ‖w‖
  have hr_ge : 1 ≤ r := one_le_norm_sub_smul_sphereGradient f τ x
  have hr_ne : r ≠ 0 := by linarith
  have hr_sq : r ^ 2 = 1 + τ ^ 2 * ‖v‖ ^ 2 := norm_sq_sub_smul_sphereGradient f τ x
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  let d : EuclideanSpace ℝ (Fin n) := (sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n)) - x
  have hvx : ⟪v, (x : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
    rw [real_inner_comm]; exact inner_sphereGradient_right f x
  have hinner : ⟪(sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n))⟫ = r⁻¹ := by
    change ⟪r⁻¹ • w, (x : EuclideanSpace ℝ (Fin n))⟫ = r⁻¹
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hx_norm,
      real_inner_smul_left, hvx]
    ring
  have hd_norm_sq : ‖d‖ ^ 2 = 2 - 2 * r⁻¹ := by
    have hs_norm : ‖(sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (sphereDescentStep f τ x).2
    change ‖(sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n)) - x‖ ^ 2 = 2 - 2 * r⁻¹
    rw [norm_sub_sq_real, hs_norm, hx_norm, hinner]
    ring
  have hmul : ‖d‖ ^ 2 * (r * (r + 1)) = 2 * (τ * ‖v‖) ^ 2 := by
    have h1 : ‖d‖ ^ 2 * r = 2 * (r - 1) := by
      calc ‖d‖ ^ 2 * r = (2 - 2 * r⁻¹) * r := by rw [hd_norm_sq]
        _ = 2 * r - 2 * (r⁻¹ * r) := by ring
        _ = 2 * (r - 1) := by rw [inv_mul_cancel₀ hr_ne]; ring
    calc ‖d‖ ^ 2 * (r * (r + 1)) = (‖d‖ ^ 2 * r) * (r + 1) := by ring
      _ = 2 * (r ^ 2 - 1) := by rw [h1]; ring
      _ = 2 * (τ * ‖v‖) ^ 2 := by rw [hr_sq]; ring
  have h_two_le : 2 ≤ r * (r + 1) := by nlinarith
  have hd_sq_le : ‖d‖ ^ 2 ≤ (τ * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖d‖]
  have hd_nonneg : 0 ≤ ‖d‖ := norm_nonneg d
  have hτv_nonneg : 0 ≤ τ * ‖v‖ := by positivity
  nlinarith

private theorem exists_sphereDescent {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf_c1 : IsSphereC1 f)
    (c : ℝ) {N : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hN_open : IsOpen N)
    (hKN : {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      f x = c ∧ IsSphereCriticalPoint f x} ⊆ N) :
    ∃ ε > 0, ∃ τ > 0,
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f x ≤ c + ε → x ∉ N → f (sphereDescentStep f τ x) ≤ c - ε := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let g := radialSphereExtend f
  -- Step 1: Separate critical values outside `N` from `c` by `δ > 0`.
  let C₀ : Set S := {x : S | IsSphereCriticalPoint f x} \ N
  have hC₀_compact : IsCompact C₀ := by
    have hcrit_closed : IsClosed {x : S | IsSphereCriticalPoint f x} := by
      simp_rw [isSphereCriticalPoint_iff]
      exact isClosed_eq hf_c1.continuous_sphereGradient continuous_const
    exact (hcrit_closed.sdiff hN_open).isCompact
  have hδ_ex : ∃ δ > 0, ∀ x ∈ C₀, δ < |f x - c| := by
    rcases C₀.eq_empty_or_nonempty with hC₀_emp | hC₀_ne
    · exact ⟨1, zero_lt_one, by simp [hC₀_emp]⟩
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := hC₀_compact.exists_isMinOn hC₀_ne
        (hf_c1.continuous.sub continuous_const).abs.continuousOn
      have hx₀_ne : |f x₀ - c| ≠ 0 := fun h0 ↦
        hx₀.2 (hKN ⟨sub_eq_zero.mp (abs_eq_zero.mp h0), hx₀.1⟩)
      have hx₀_pos : 0 < |f x₀ - c| := lt_of_le_of_ne (abs_nonneg _) hx₀_ne.symm
      exact ⟨|f x₀ - c| / 2, half_pos hx₀_pos,
        fun x hx ↦ (half_lt_self hx₀_pos).trans_le (hx₀_min hx)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex
  -- Step 2: Positive lower bound `α > 0` for `‖sphereGradient f‖` on `{|f - c| ≤ δ} \ N`.
  let B : Set S := {x : S | |f x - c| ≤ δ} \ N
  have hB_compact : IsCompact B :=
    ((isClosed_le (hf_c1.continuous.sub continuous_const).abs
      continuous_const).sdiff hN_open).isCompact
  have hα_ex : ∃ α > 0, ∀ x ∈ B, α ≤ ‖sphereGradient f x‖ := by
    rcases B.eq_empty_or_nonempty with hB_emp | hB_ne
    · exact ⟨1, zero_lt_one, by simp [hB_emp]⟩
    · obtain ⟨x₁, hx₁, hx₁_min⟩ := hB_compact.exists_isMinOn hB_ne
        hf_c1.continuous_sphereGradient.norm.continuousOn
      have hx₁_ne : ‖sphereGradient f x₁‖ ≠ 0 := fun h0 ↦ by
        have hcrit : IsSphereCriticalPoint f x₁ :=
          isSphereCriticalPoint_iff.mpr (norm_eq_zero.mp h0)
        exact (hδ x₁ ⟨hcrit, hx₁.2⟩).not_ge hx₁.1
      exact ⟨‖sphereGradient f x₁‖, lt_of_le_of_ne (norm_nonneg _) hx₁_ne.symm,
        fun x hx ↦ hx₁_min hx⟩
  obtain ⟨α, hα_pos, hα⟩ := hα_ex
  -- Step 3: Upper bound `M` on `‖sphereGradient f‖` and uniform continuity of `gradient g` on `W`.
  have hS_compact : IsCompact (univ : Set S) :=
    (isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)).isCompact_univ
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp
    (hS_compact.image hf_c1.continuous_sphereGradient).isBounded
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ x : S, ‖sphereGradient f x‖ ≤ M :=
    fun x ↦ (hM₀ _ (mem_image_of_mem _ (mem_univ x))).trans (le_max_left M₀ 1)
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall 0 (3 / 2) ∩ {z : EuclideanSpace ℝ (Fin n) | 1 / 2 ≤ ‖z‖}
  have hW_compact : IsCompact W :=
    (isCompact_closedBall 0 (3 / 2)).inter_right (isClosed_le continuous_const continuous_norm)
  have hW_sub : W ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro z hz h0
    rw [mem_singleton_iff] at h0
    have hz_ge := hz.2
    simp [h0] at hz_ge
    linarith
  have hc_fderiv : ContinuousOn (fderiv ℝ g) ({0}ᶜ) :=
    hf_c1.contDiffOn_radialSphereExtend.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl
  have hc_grad : ContinuousOn (gradient g) ({0}ᶜ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hc_fderiv
  have hc_grad_W : ContinuousOn (gradient g) W := hc_grad.mono hW_sub
  obtain ⟨L₀, hL₀⟩ := isBounded_iff_forall_norm_le.mp
    (hW_compact.image_of_continuousOn hc_grad_W).isBounded
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hL_bound : ∀ z ∈ W, ‖gradient g z‖ ≤ L :=
    fun z hz ↦ (hL₀ _ (mem_image_of_mem _ hz)).trans (le_max_left L₀ 1)
  have huc : UniformContinuousOn (gradient g) W :=
    hW_compact.uniformContinuousOn_of_continuous hc_grad_W
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (α / 8) (by positivity)
  -- Step 4: Choose `τ > 0` and `ε > 0`.
  let τ : ℝ := min (min (1 / (2 * M)) (δ / (2 * L * M))) (min (1 / (8 * L)) (δ_uc / (2 * M)))
  have hτ_pos : 0 < τ := by positivity
  have hτ_le1 : τ ≤ 1 / (2 * M) := (min_le_left _ _).trans (min_le_left _ _)
  have hτ_le2 : τ ≤ δ / (2 * L * M) := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_le3 : τ ≤ 1 / (8 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_le4 : τ ≤ δ_uc / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hτM_half : τ * M ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hτ_le1 hM_pos.le).trans_eq (by field_simp)
  have hLτM_delta : L * (τ * M) ≤ δ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hτ_le2 hM_pos.le) hL_pos.le
    calc L * (τ * M) ≤ L * (δ / (2 * L * M) * M) := h1
      _ = δ / 2 := by field_simp
  have hLτ_eighth : L * τ ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hτ_le3 hL_pos.le).trans_eq (by field_simp)
  have hτM_uc : τ * M < δ_uc := by
    have h1 : τ * M ≤ δ_uc / 2 :=
      (mul_le_mul_of_nonneg_right hτ_le4 hM_pos.le).trans_eq (by field_simp)
    linarith
  let ε : ℝ := min (δ / 2) (τ * α ^ 2 / 8)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, τ, hτ_pos, fun x hfx hxN ↦ ?_⟩
  -- Step 5: Mean value theorem along the chord `[x, sphereDescentStep f τ x]`.
  let v := sphereGradient f x
  let d : EuclideanSpace ℝ (Fin n) := (sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n)) - x
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hx_W : (x : EuclideanSpace ℝ (Fin n)) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hx_norm]; norm_num
    · change 1 / 2 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖
      rw [hx_norm]; norm_num
  have hd_le_τv : ‖d‖ ≤ τ * ‖v‖ := norm_sphereDescentStep_sub_le f hτ_pos.le x
  have hd_le_τM : ‖d‖ ≤ τ * M :=
    hd_le_τv.trans (mul_le_mul_of_nonneg_left (hM_bound x) hτ_pos.le)
  have hd_half : ‖d‖ ≤ 1 / 2 := hd_le_τM.trans hτM_half
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (x : EuclideanSpace ℝ (Fin n)) + t • d
  have hγ_W : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := fun t ht ↦ by
    have htd : ‖t • d‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg d]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      calc ‖(x : EuclideanSpace ℝ (Fin n)) + t • d‖
          ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ + ‖t • d‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 2 := by linarith [hx_norm]
        _ = 3 / 2 := by norm_num
    · change 1 / 2 ≤ ‖(x : EuclideanSpace ℝ (Fin n)) + t • d‖
      have hrev := norm_sub_norm_le (x : EuclideanSpace ℝ (Fin n)) (-(t • d))
      rw [sub_neg_eq_add, norm_neg, hx_norm] at hrev
      linarith
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g (γ s)) ⟪gradient g (γ t), d⟫ t := fun t ht ↦ by
    have hγ_ne : γ t ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := hW_sub (hγ_W t ht)
    have hg_diff : DifferentiableAt ℝ g (γ t) :=
      (hf_c1.contDiffOn_radialSphereExtend.differentiableOn one_ne_zero
        (γ t) hγ_ne).differentiableAt (isOpen_compl_singleton.mem_nhds hγ_ne)
    have hγ_deriv : HasDerivAt γ d t := by
      have h0 := (hasDerivAt_const t (x : EuclideanSpace ℝ (Fin n))).add
        ((hasDerivAt_id t).smul_const d)
      rw [zero_add, one_smul] at h0
      exact h0
    have hcomp := hg_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ_deriv
    simpa [Function.comp_def] using hcomp
  have hcont_on : ContinuousOn (fun s ↦ g (γ s)) (Icc 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ g (γ s))
    (fun s ↦ ⟪gradient g (γ s), d⟫) zero_lt_one hcont_on
    fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht)
  have hγ0 : g (γ 0) = f x := by simp [γ, g, radialSphereExtend_coe]
  have hγ1 : g (γ 1) = f (sphereDescentStep f τ x) := by
    have h1 : γ 1 = (sphereDescentStep f τ x : EuclideanSpace ℝ (Fin n)) := by simp [γ, d]
    rw [h1]; exact radialSphereExtend_coe f _
  rw [hγ0, hγ1, sub_zero, div_one] at hslope
  let z := γ t₀
  have hz_W : z ∈ W := hγ_W t₀ (Ioo_subset_Icc_self ht₀)
  have hzx_le : ‖z - (x : EuclideanSpace ℝ (Fin n))‖ ≤ τ * M := by
    have hsub : z - (x : EuclideanSpace ℝ (Fin n)) = t₀ • d := by simp [z, γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht₀.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht₀.2.le).trans hd_le_τM
  -- Step 6: Conclude in both regimes `f x < c - δ` and `c - δ ≤ f x`.
  by_cases hlow : f x < c - δ
  · have hstep_bound : ⟪gradient g z, d⟫ ≤ δ / 2 :=
      calc ⟪gradient g z, d⟫ ≤ ‖gradient g z‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ L * (τ * M) :=
          mul_le_mul (hL_bound z hz_W) hd_le_τM (norm_nonneg _) hL_pos.le
        _ ≤ δ / 2 := hLτM_delta
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    linarith [hslope]
  · have hfx_ge : c - δ ≤ f x := not_lt.mp hlow
    have hε_le_δ : ε ≤ δ := (min_le_left _ _).trans (by linarith)
    have h_abs : |f x - c| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hxB : x ∈ B := ⟨h_abs, hxN⟩
    have hα_v : α ≤ ‖v‖ := hα x hxB
    let w := (x : EuclideanSpace ℝ (Fin n)) - τ • v
    let r := ‖w‖
    have hr_ge : 1 ≤ r := one_le_norm_sub_smul_sphereGradient f τ x
    have hr_pos : 0 < r := by linarith
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = 1 + τ ^ 2 * ‖v‖ ^ 2 := norm_sq_sub_smul_sphereGradient f τ x
    have hr_le_two : r ≤ 2 := by
      have hw_le : r ≤ 1 + τ * ‖v‖ := by
        calc ‖(x : EuclideanSpace ℝ (Fin n)) - τ • v‖
            ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ + ‖τ • v‖ := norm_sub_le _ _
          _ = 1 + τ * ‖v‖ := by rw [hx_norm, norm_smul, Real.norm_of_nonneg hτ_pos.le]
      have hτv_half : τ * ‖v‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hM_bound x) hτ_pos.le).trans hτM_half
      linarith
    have hd_decomp : d = (r⁻¹ - 1) • (x : EuclideanSpace ℝ (Fin n)) - (r⁻¹ * τ) • v := by
      change r⁻¹ • ((x : EuclideanSpace ℝ (Fin n)) - τ • v) - (x : EuclideanSpace ℝ (Fin n)) = _
      rw [smul_sub, smul_smul, sub_smul, one_smul]
      abel
    -- Term 1: `⟪v, d⟫ ≤ -(1 / 2) * (τ * ‖v‖ ^ 2)`
    have hvx : ⟪v, (x : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
      rw [real_inner_comm]; exact inner_sphereGradient_right f x
    have h_vd : ⟪v, d⟫ ≤ -(1 / 2) * (τ * ‖v‖ ^ 2) := by
      have hv_eq : ⟪v, d⟫ = -r⁻¹ * (τ * ‖v‖ ^ 2) := by
        rw [hd_decomp, inner_sub_right, inner_smul_right, hvx,
          inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hinv : (1 / 2 : ℝ) ≤ r⁻¹ := by
        simpa only [one_div] using inv_anti₀ hr_pos hr_le_two
      have hmul_le : (1 / 2) * (τ * ‖v‖ ^ 2) ≤ r⁻¹ * (τ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      linarith
    -- Term 2: radial error `β * ⟪x, d⟫ ≤ (1 / 8) * (τ * ‖v‖ ^ 2)`
    let β : ℝ := ⟪(x : EuclideanSpace ℝ (Fin n)), gradient g x⟫
    have hβ_abs : |β| ≤ L := by
      calc |⟪(x : EuclideanSpace ℝ (Fin n)), gradient g x⟫|
          ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖gradient g x‖ := abs_real_inner_le_norm _ _
        _ = ‖gradient g x‖ := by rw [hx_norm, one_mul]
        _ ≤ L := hL_bound x hx_W
    have h_xd : ⟪(x : EuclideanSpace ℝ (Fin n)), d⟫ = r⁻¹ - 1 := by
      rw [hd_decomp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_norm,
        inner_smul_right, inner_sphereGradient_right]
      ring
    have h_one_sub_inv_nonneg : 0 ≤ 1 - r⁻¹ := by
      have hr_inv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge
      linarith
    have h_one_sub_inv_le : 1 - r⁻¹ ≤ τ ^ 2 * ‖v‖ ^ 2 := by
      have hid : (1 - r⁻¹) * (r * (r + 1)) = τ ^ 2 * ‖v‖ ^ 2 := by
        have h1 : (1 - r⁻¹) * r = r - 1 := by
          calc (1 - r⁻¹) * r = r - r⁻¹ * r := by ring
            _ = r - 1 := by rw [inv_mul_cancel₀ hr_ne]
        calc (1 - r⁻¹) * (r * (r + 1)) = ((1 - r⁻¹) * r) * (r + 1) := by ring
          _ = r ^ 2 - 1 := by rw [h1]; ring
          _ = τ ^ 2 * ‖v‖ ^ 2 := by rw [hr_sq]; ring
      have h_two_le : 1 ≤ r * (r + 1) := by
        have hr1 : 1 ≤ r + 1 := by linarith
        exact one_le_mul_of_one_le_of_one_le hr_ge hr1
      have hle_prod : (1 - r⁻¹) * 1 ≤ (1 - r⁻¹) * (r * (r + 1)) :=
        mul_le_mul_of_nonneg_left h_two_le h_one_sub_inv_nonneg
      linarith
    have h_rad : β * ⟪(x : EuclideanSpace ℝ (Fin n)), d⟫ ≤ (1 / 8) * (τ * ‖v‖ ^ 2) := by
      rw [h_xd]
      calc β * (r⁻¹ - 1) ≤ |β * (r⁻¹ - 1)| := le_abs_self _
        _ = |β| * |r⁻¹ - 1| := abs_mul _ _
        _ = |β| * (1 - r⁻¹) := by
          rw [abs_sub_comm, abs_of_nonneg h_one_sub_inv_nonneg]
        _ ≤ L * (τ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul hβ_abs h_one_sub_inv_le h_one_sub_inv_nonneg hL_pos.le
        _ = (L * τ) * (τ * ‖v‖ ^ 2) := by ring
        _ ≤ (1 / 8) * (τ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hLτ_eighth (by positivity)
    -- Term 3: uniform continuity remainder `⟪gradient g z - gradient g x, d⟫`
    have hdist_uc : dist (gradient g z) (gradient g x) < α / 8 :=
      hδ_uc z hz_W x hx_W (by rw [dist_eq_norm]; exact hzx_le.trans_lt hτM_uc)
    have h_rem : ⟪gradient g z - gradient g x, d⟫ ≤ (1 / 8) * (τ * ‖v‖ ^ 2) := by
      rw [dist_eq_norm] at hdist_uc
      calc ⟪gradient g z - gradient g x, d⟫
          ≤ ‖gradient g z - gradient g x‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (α / 8) * (τ * ‖v‖) :=
          mul_le_mul hdist_uc.le hd_le_τv (norm_nonneg _) (by positivity)
        _ ≤ (‖v‖ / 8) * (τ * ‖v‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 8) * (τ * ‖v‖ ^ 2) := by ring
    -- Combine all three terms using `gradient g x = β • x + v`.
    have hgrad_split : gradient g z =
        β • (x : EuclideanSpace ℝ (Fin n)) + v + (gradient g z - gradient g x) := by
      have horth := eq_inner_smul_add_orthProj (x : EuclideanSpace ℝ (Fin n)) (gradient g x)
      rw [← sphereGradient_def f x] at horth
      calc gradient g z = gradient g x + (gradient g z - gradient g x) := by abel
        _ = β • (x : EuclideanSpace ℝ (Fin n)) + v + (gradient g z - gradient g x) := by
          rw [← horth]
    have hinner_split : ⟪gradient g z, d⟫ =
        β * ⟪(x : EuclideanSpace ℝ (Fin n)), d⟫ + ⟪v, d⟫ +
          ⟪gradient g z - gradient g x, d⟫ := by
      nth_rw 1 [hgrad_split]
      rw [inner_add_left, inner_add_left, real_inner_smul_left]
    have hα_sq : τ * α ^ 2 ≤ τ * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_pos.le hα_v 2) hτ_pos.le
    have hε_le_step : ε ≤ τ * α ^ 2 / 8 := min_le_right _ _
    linarith [hslope, hinner_split, h_vd, h_rad, h_rem, hα_sq, hε_le_step]

/-! ### Krasnoselskii–Rabinowitz minimax critical levels and main theorem -/

private def admissibleFamily (m j : ℕ) :
    Set (Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :=
  {A | IsClosed A ∧ (∀ x ∈ A, -x ∈ A) ∧ ¬ HasOddNonvanishing A j}

private theorem nonempty_of_mem_admissibleFamily {m j : ℕ}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hA : A ∈ admissibleFamily m j) : A.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact hA.2.2 ((hasOddNonvanishing_zero_iff.mpr rfl).mono_nat (Nat.zero_le j))

private theorem admissibleFamily_anti {m j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    admissibleFamily m j₂ ⊆ admissibleFamily m j₁ :=
  fun _ ⟨hclosed, hsymm, hnot⟩ ↦ ⟨hclosed, hsymm, fun h ↦ hnot (h.mono_nat hj)⟩

private theorem univ_mem_admissibleFamily {m j : ℕ} (hj : j ≤ m) :
    (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) ∈ admissibleFamily m j :=
  ⟨isClosed_univ, fun _ _ ↦ mem_univ _,
    fun h ↦ not_hasOddNonvanishing_univ m (h.mono_nat hj)⟩

private theorem sdiff_mem_admissibleFamily {m j : ℕ}
    {A N : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (hA : A ∈ admissibleFamily m (j + 1)) (hN_open : IsOpen N)
    (hN_symm : ∀ x ∈ N, -x ∈ N) (hN_odd : HasOddNonvanishing N 1) :
    A \ N ∈ admissibleFamily m j := by
  refine ⟨hA.1.sdiff hN_open, fun x hx ↦ ⟨hA.2.1 x hx.1, fun hnx ↦ ?_⟩, fun hdiff ↦ ?_⟩
  · have hxN := hN_symm (-x) hnx
    rw [neg_neg] at hxN
    exact hx.2 hxN
  · have hunion : HasOddNonvanishing ((A \ N) ∪ N) (j + 1) := hdiff.union_add hN_odd
    have hsub : A ⊆ (A \ N) ∪ N := by rw [sdiff_union_self]; exact subset_union_left
    exact hA.2.2 (hunion.mono_set hsub)

private theorem image_mem_admissibleFamily {m j : ℕ}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    {η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hA : A ∈ admissibleFamily m j) (hη_cont : Continuous η) (hη_odd : ∀ x, η (-x) = -η x) :
    η '' A ∈ admissibleFamily m j := by
  refine ⟨(hA.1.isCompact.image hη_cont).isClosed, ?_,
    fun himg ↦ hA.2.2 (himg.preimage_odd hη_cont hη_odd)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hA.2.1 x hx, hη_odd x⟩

private noncomputable def minimaxLevel {m : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) (j : ℕ) : ℝ :=
  sInf ((fun A ↦ sSup (f '' A)) '' admissibleFamily m j)

private theorem exists_sphere_bounds {m : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ} (hf_c1 : IsSphereC1 f) :
    ∃ b₁ b₂ : ℝ, ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      b₁ ≤ f x ∧ f x ≤ b₂ := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcomp : IsCompact (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :=
    (isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)).isCompact_univ
  obtain ⟨x₁, _, hx₁⟩ := hcomp.exists_isMinOn ⟨e₀, mem_univ _⟩ hf_c1.continuous.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := hcomp.exists_isMaxOn ⟨e₀, mem_univ _⟩ hf_c1.continuous.continuousOn
  exact ⟨f x₁, f x₂, fun x ↦ ⟨hx₁ (mem_univ x), hx₂ (mem_univ x)⟩⟩

private theorem bddBelow_minimaxValues {m : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ} (hf_c1 : IsSphereC1 f) (j : ℕ) :
    BddBelow ((fun A ↦ sSup (f '' A)) '' admissibleFamily m j) := by
  obtain ⟨b₁, b₂, hb⟩ := exists_sphere_bounds hf_c1
  refine ⟨b₁, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_admissibleFamily hA
  have hbdd : BddAbove (f '' A) := by
    refine ⟨b₂, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact (hb x).2
  exact (hb x₀).1.trans (le_csSup hbdd (mem_image_of_mem f hx₀))

private theorem nonempty_minimaxValues {m j : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ) (hj : j ≤ m) :
    ((fun A ↦ sSup (f '' A)) '' admissibleFamily m j).Nonempty :=
  ⟨sSup (f '' univ), mem_image_of_mem _ (univ_mem_admissibleFamily hj)⟩

private theorem minimaxLevel_mono {m j₁ j₂ : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ} (hf_c1 : IsSphereC1 f)
    (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ m) :
    minimaxLevel f j₁ ≤ minimaxLevel f j₂ :=
  csInf_le_csInf (bddBelow_minimaxValues hf_c1 j₁) (nonempty_minimaxValues f hj₂)
    (image_mono (admissibleFamily_anti hj))

private theorem exists_critical_at_minimaxLevel {m j : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf_c1 : IsSphereC1 f)
    (hf_even : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, f (-x) = f x)
    (hj : j ≤ m) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      f x = minimaxLevel f j ∧ IsSphereCriticalPoint f x := by
  by_contra hnone
  push Not at hnone
  have hsub_empty : {x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
      f x = minimaxLevel f j ∧ IsSphereCriticalPoint f x} ⊆ ∅ :=
    fun x ⟨hfx, hcrit⟩ ↦ hnone x hfx hcrit
  obtain ⟨ε, hε_pos, τ, _, hdesc⟩ := exists_sphereDescent hf_c1 (minimaxLevel f j)
    isOpen_empty hsub_empty
  have hlt : minimaxLevel f j < minimaxLevel f j + ε := by linarith
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_sup⟩ :=
    (csInf_lt_iff (bddBelow_minimaxValues hf_c1 j) (nonempty_minimaxValues f hj)).mp hlt
  obtain ⟨_, b₂, hb⟩ := exists_sphere_bounds hf_c1
  have hbdd_A : BddAbove (f '' A) := by
    refine ⟨b₂, ?_⟩; rintro _ ⟨x, _, rfl⟩; exact (hb x).2
  let A' := sphereDescentStep f τ '' A
  have hA'_mem : A' ∈ admissibleFamily m j :=
    image_mem_admissibleFamily hA (continuous_sphereDescentStep hf_c1 τ)
      (sphereDescentStep_neg hf_even τ)
  have hle_inf : minimaxLevel f j ≤ sSup (f '' A') :=
    csInf_le (bddBelow_minimaxValues hf_c1 j) (mem_image_of_mem _ hA'_mem)
  have hsup_le : sSup (f '' A') ≤ minimaxLevel f j - ε := by
    refine csSup_le ((nonempty_of_mem_admissibleFamily hA'_mem).image f) ?_
    rintro _ ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    have hfx_le : f x ≤ minimaxLevel f j + ε :=
      (le_csSup hbdd_A (mem_image_of_mem f hxA)).trans hA_sup.le
    exact hdesc x hfx_le (notMem_empty x)
  linarith

private theorem not_hasOddNonvanishing_critical_of_minimaxLevel_eq {m j : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hf_c1 : IsSphereC1 f)
    (hf_even : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, f (-x) = f x)
    (hj : j + 1 ≤ m) (heq : minimaxLevel f j = minimaxLevel f (j + 1)) :
    ¬ HasOddNonvanishing {x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
      f x = minimaxLevel f j ∧ IsSphereCriticalPoint f x} 1 := by
  rintro ⟨φ, hφ_cont, hφ_odd, hφ_ne⟩
  let N : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    {x | φ (x : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0}
  have hN_open : IsOpen N :=
    isOpen_ne_fun (hφ_cont.comp continuous_subtype_val) continuous_const
  have hN_symm : ∀ x ∈ N, -x ∈ N := fun x hx ↦ by
    change φ ((-x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
      EuclideanSpace ℝ (Fin (m + 1))) ≠ 0
    rw [coe_neg_sphere, hφ_odd]
    exact neg_ne_zero.mpr hx
  have hN_odd : HasOddNonvanishing N 1 := ⟨φ, hφ_cont, hφ_odd, fun _ hx ↦ hx⟩
  obtain ⟨ε, hε_pos, τ, _, hdesc⟩ := exists_sphereDescent hf_c1 (minimaxLevel f j) hN_open hφ_ne
  have hlt : minimaxLevel f (j + 1) < minimaxLevel f j + ε := by linarith
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_sup⟩ :=
    (csInf_lt_iff (bddBelow_minimaxValues hf_c1 (j + 1)) (nonempty_minimaxValues f hj)).mp hlt
  obtain ⟨_, b₂, hb⟩ := exists_sphere_bounds hf_c1
  have hbdd_A : BddAbove (f '' A) := by
    refine ⟨b₂, ?_⟩; rintro _ ⟨x, _, rfl⟩; exact (hb x).2
  let A' := sphereDescentStep f τ '' (A \ N)
  have hA'_mem : A' ∈ admissibleFamily m j :=
    image_mem_admissibleFamily (sdiff_mem_admissibleFamily hA hN_open hN_symm hN_odd)
      (continuous_sphereDescentStep hf_c1 τ) (sphereDescentStep_neg hf_even τ)
  have hle_inf : minimaxLevel f j ≤ sSup (f '' A') :=
    csInf_le (bddBelow_minimaxValues hf_c1 j) (mem_image_of_mem _ hA'_mem)
  have hsup_le : sSup (f '' A') ≤ minimaxLevel f j - ε := by
    refine csSup_le ((nonempty_of_mem_admissibleFamily hA'_mem).image f) ?_
    rintro _ ⟨_, ⟨x, ⟨hxA, hxN⟩, rfl⟩, rfl⟩
    have hfx_le : f x ≤ minimaxLevel f j + ε :=
      (le_csSup hbdd_A (mem_image_of_mem f hxA)).trans hA_sup.le
    exact hdesc x hfx_le hxN
  linarith

private theorem exists_non_antipodal_of_infinite {n : ℕ}
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hC : C.Infinite) :
    ∀ k : ℕ, ∃ x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i, x i ∈ C) ∧
      ∀ i j, i ≠ j →
        (x i : EuclideanSpace ℝ (Fin n)) ≠ x j ∧
          (x i : EuclideanSpace ℝ (Fin n)) ≠ -(x j : EuclideanSpace ℝ (Fin n))
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1 => by
      obtain ⟨x, hx_mem, hx_dist⟩ := exists_non_antipodal_of_infinite hC k
      let Used : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        range x ∪ range fun i ↦ -x i
      have hUsed_fin : Used.Finite := (finite_range x).union (finite_range _)
      obtain ⟨z, hzC, hz_not⟩ := (hC.sdiff hUsed_fin).nonempty
      have hz_ne : ∀ i : Fin k,
          (z : EuclideanSpace ℝ (Fin n)) ≠ x i ∧
            (z : EuclideanSpace ℝ (Fin n)) ≠ -(x i : EuclideanSpace ℝ (Fin n)) := by
        intro i
        refine ⟨fun heq ↦ hz_not (Or.inl ⟨i, Subtype.ext heq.symm⟩),
          fun heq ↦ hz_not (Or.inr ⟨i, Subtype.ext (by simpa [coe_neg_sphere] using heq.symm)⟩)⟩
      refine ⟨Fin.cons z x, fun i ↦ Fin.cases hzC hx_mem i, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases ?_ ?_ j
        · intro h0; exact absurd rfl h0
        · intro j' _; exact hz_ne j'
      · intro i' j
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨h1, h2⟩ := hz_ne i'
          exact ⟨h1.symm, fun hneg ↦ h2 (neg_eq_iff_eq_neg.mp hneg.symm)⟩
        · intro j' hsucc
          exact hx_dist i' j' fun hij ↦ hsucc (congrArg Fin.succ hij)

/-- **Lusternik–Schnirelmann theorem for even `C^1` functions on the Euclidean sphere**
(pairwise non-antipodal representative form): every even `C^1` function `f : S^{n-1} → ℝ` admits
`n` critical points `x_0, ..., x_{n-1} ∈ S^{n-1}` (with `-x_i` also critical) such that for all
`i ≠ j`, `x_i ≠ x_j` and `x_i ≠ -x_j`. -/
theorem lusternik_schnirelmann_even_c1_sphere_non_antipodal {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_c1 : IsSphereC1 f)
    (hf_even : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-x) = f x) :
    ∃ x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i, IsSphereCriticalPoint f (x i) ∧ IsSphereCriticalPoint f (-x i)) ∧
      ∀ i j, i ≠ j →
        (x i : EuclideanSpace ℝ (Fin n)) ≠ x j ∧
          (x i : EuclideanSpace ℝ (Fin n)) ≠ -(x j : EuclideanSpace ℝ (Fin n)) := by
  rcases n with _ | m
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · let Crit : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      {x | IsSphereCriticalPoint f x}
    by_cases hfin : Crit.Finite
    · have hstep_lt : ∀ j, j + 1 ≤ m → minimaxLevel f j < minimaxLevel f (j + 1) := by
        intro j hj
        have hle := minimaxLevel_mono hf_c1 (Nat.le_succ j) hj
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hK_fin : {x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
            f x = minimaxLevel f j ∧ IsSphereCriticalPoint f x}.Finite :=
          hfin.subset fun _ hx ↦ hx.2
        exact not_hasOddNonvanishing_critical_of_minimaxLevel_eq hf_c1 hf_even hj heq
          (hasOddNonvanishing_one_of_finite hK_fin)
      have hstrict : ∀ {a b : ℕ}, a < b → b ≤ m → minimaxLevel f a < minimaxLevel f b := by
        intro a b hab hbm
        induction b with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
          · exact hstep_lt a hbm
          · exact (ih hlt (by omega)).trans (hstep_lt k hbm)
      have hex : ∀ i : Fin (m + 1), ∃ z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          f z = minimaxLevel f i.1 ∧ IsSphereCriticalPoint f z :=
        fun i ↦ exists_critical_at_minimaxLevel hf_c1 hf_even (Nat.le_of_lt_succ i.2)
      choose x hx_val hx_crit using hex
      refine ⟨x, fun i ↦ ⟨hx_crit i, (hx_crit i).neg_of_even hf_even⟩, fun i j hne ↦ ?_⟩
      have hval_ne : minimaxLevel f i.1 ≠ minimaxLevel f j.1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (hstrict hlt (Nat.le_of_lt_succ j.2)).ne
        · exact (hstrict hgt (Nat.le_of_lt_succ i.2)).ne'
      refine ⟨fun heq ↦ hval_ne ?_, fun hneg ↦ hval_ne ?_⟩
      · rw [← hx_val i, ← hx_val j, Subtype.ext heq]
      · have hx_eq : x i = -x j := Subtype.ext (by simpa [coe_neg_sphere] using hneg)
        rw [← hx_val i, ← hx_val j, hx_eq, hf_even]
    · obtain ⟨x, hx_mem, hx_dist⟩ :=
        exists_non_antipodal_of_infinite (Set.not_finite.mp hfin) (m + 1)
      exact ⟨x, fun i ↦ ⟨hx_mem i, (hx_mem i).neg_of_even hf_even⟩, hx_dist⟩

/-- **Lusternik–Schnirelmann theorem for even `C^1` functions on the Euclidean sphere**:
every even `C^1` function `f : S^{n-1} → ℝ` admits at least `n` distinct antipodal pairs
`{x_i, -x_i}` of critical points on `S^{n-1}`. -/
theorem lusternik_schnirelmann_even_c1_sphere {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf_c1 : IsSphereC1 f)
    (hf_even : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-x) = f x) :
    ∃ x : Fin n → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∀ i, IsSphereCriticalPoint f (x i)) ∧
      ∀ i j, i ≠ j →
        ({(x i : EuclideanSpace ℝ (Fin n)), -(x i : EuclideanSpace ℝ (Fin n))} :
            Set (EuclideanSpace ℝ (Fin n))) ≠
          {(x j : EuclideanSpace ℝ (Fin n)), -(x j : EuclideanSpace ℝ (Fin n))} := by
  obtain ⟨x, hx_crit, hx_dist⟩ :=
    lusternik_schnirelmann_even_c1_sphere_non_antipodal hf_c1 hf_even
  exact ⟨x, fun i ↦ (hx_crit i).1,
    fun i j hne ↦ pair_neg_ne_of_ne_of_ne_neg (hx_dist i j hne).1 (hx_dist i j hne).2⟩

end Papers.arxiv_2511_22393

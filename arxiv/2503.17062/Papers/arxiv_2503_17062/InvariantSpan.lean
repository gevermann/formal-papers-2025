module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17062.KaltonDirectSum

import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Finite-Dimensional Coincidence and Invariant Linear Spans

This module establishes the finite-set coincidence of topological linear independence, topological
independence, and linear independence together with the invariant linear span theorem from Jan
Spěvák's preprint *"Topologically independent sets in topological groups and vector spaces"*
(`arXiv:2503.17062v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `TopologicallyLinearlyIndependent.topologicallyAddIndependent`,
  `TopologicallyAddIndependent.linearIndependent`,
  `linearIndependent_topologicallyLinearlyIndependent_of_finite`,
  `finite_topologicallyLinearlyIndependent_tfae`: chain of implications from topological linear
  independence to additive topological independence to `ℝ`-linear independence, and their
  three-way equivalence for finite subsets of Hausdorff real topological vector spaces.
* `minimalSet_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable`,
  `MinimalSet.linearIndependent`, `MinimalSet.not_zero_mem`: minimality of simultaneously
  additively topologically independent and absolutely Cauchy summable sets, and linear
  independence of minimal sets.
* `spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet` and
  `spanContinuousLinearEquiv_of_isAddKaltonDirectSum`: canonical continuous linear isomorphism
  `TychonoffDirectSum A (fun _ ↦ ℝ) ≃L[ℝ] Submodule.span ℝ A` for minimal absolutely Cauchy
  summable sets and additive Kalton direct sums.

## Source correspondence

* Lemma 3.3 (`\label{lemma:finite:all:the:same}`, `main.tex` lines 371–385 of
  `arXiv:2503.17062v1`) and inline diagram arrow `(d)` (`main.tex` lines 363–366):
  `TopologicallyLinearlyIndependent.topologicallyAddIndependent`,
  `TopologicallyAddIndependent.linearIndependent`,
  `linearIndependent_topologicallyLinearlyIndependent_of_finite`,
  `finite_topologicallyLinearlyIndependent_tfae`, `MinimalSet.linearIndependent`.
* Cited invariant linear span prerequisites (`[PS, Proposition 3.3 & Corollary 3.5]`, invoked in
  the proofs of Theorems 2.9 and 3.8 at `main.tex` lines 330 and 451–453 of `arXiv:2503.17062v1`):
  `minimalSet_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable`,
  `spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet`,
  `spanContinuousLinearEquiv_of_isAddKaltonDirectSum`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology PaperLib
open scoped BigOperators Pointwise

namespace Papers.arxiv_2503_17062

/-! ### 1. Simultaneous Dirichlet Approximation & Lemma 3.3 (`lemma:finite:all:the:same`) -/

section Lemma33

private theorem exists_open_balanced_nhds_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {W : Set E} (hW : W ∈ 𝓝 (0 : E)) :
    ∃ V : Set E, IsOpen V ∧ Balanced ℝ V ∧ (0 : E) ∈ V ∧ V ⊆ W :=
  have h0V : (0 : E) ∈ interior (balancedCore ℝ W) :=
    mem_of_mem_nhds (interior_mem_nhds.mpr (balancedCore_mem_nhds_zero hW))
  ⟨interior (balancedCore ℝ W), isOpen_interior, (balancedCore.balanced W).interior h0V,
    h0V, interior_subset.trans (balancedCore_subset W)⟩

private theorem exists_nat_inv_lt {δ : ℝ} (hδpos : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos one_pos hδpos]
  have hNinv : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    linarith [(div_lt_iff₀ hδpos).mp hN]
  exact ⟨N, hNpos, hNinv⟩

private theorem exists_dirichlet_approx {ι : Type*} [Fintype ι] (c : ι → ℝ) {δ : ℝ}
    (_hδpos : 0 < δ) {N : ℕ} (hNpos : 0 < N) (hNinv : 1 / (N : ℝ) < δ) :
    ∃ (q : ℕ) (z : ι → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card ι ∧
      (∀ i : ι, |(q : ℝ) * c i - (z i : ℝ)| < δ) ∧
      ∀ i : ι, c i = 1 → z i = (q : ℤ) := by
  classical
  let M : ℕ := N ^ Fintype.card ι
  let box : Fin (M + 1) → (ι → Fin N) := fun k i ↦
    ⟨Int.toNat ⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * c i)⌋, by
      have h0 : 0 ≤ Int.fract ((k.1 : ℝ) * c i) := Int.fract_nonneg _
      have h1 : Int.fract ((k.1 : ℝ) * c i) < 1 := Int.fract_lt_one _
      have hmul0 : 0 ≤ (N : ℝ) * Int.fract ((k.1 : ℝ) * c i) :=
        mul_nonneg (Nat.cast_nonneg N) h0
      have hmul1 : (N : ℝ) * Int.fract ((k.1 : ℝ) * c i) < (N : ℝ) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left h1 (Nat.cast_pos.mpr hNpos)
      have hfl : ⌊(N : ℝ) * Int.fract ((k.1 : ℝ) * c i)⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by simpa using hmul1)
      exact (Int.toNat_lt (Int.floor_nonneg.mpr hmul0)).mpr hfl⟩
  have hcard : Fintype.card (ι → Fin N) < Fintype.card (Fin (M + 1)) := by simp [M]
  obtain ⟨k₁, k₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hex : ∃ a b : Fin (M + 1), a.1 < b.1 ∧ box a = box b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hbox⟩
    · exact ⟨k₂, k₁, hgt, hbox.symm⟩
  obtain ⟨a, b, hab, hab_box⟩ := hex
  let q : ℕ := b.1 - a.1
  let z : ι → ℤ := fun i ↦ ⌊(b.1 : ℝ) * c i⌋ - ⌊(a.1 : ℝ) * c i⌋
  refine ⟨q, z, Nat.sub_pos_of_lt hab, ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hb_le : b.1 ≤ M := Nat.lt_succ_iff.mp b.2
    omega
  · have hq_real : (q : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := Nat.cast_sub hab.le
    have hident : (q : ℝ) * c i - (z i : ℝ) =
        Int.fract ((b.1 : ℝ) * c i) - Int.fract ((a.1 : ℝ) * c i) := by
      rw [hq_real, Int.fract, Int.fract]
      simp only [z, Int.cast_sub]
      ring
    rw [hident]
    have hbox_i : (box a i).1 = (box b i).1 := congrArg Fin.val (congrFun hab_box i)
    dsimp only [box] at hbox_i
    have ha_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((a.1 : ℝ) * c i)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hb_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((b.1 : ℝ) * c i)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hfl_eq : ⌊(N : ℝ) * Int.fract ((a.1 : ℝ) * c i)⌋ =
        ⌊(N : ℝ) * Int.fract ((b.1 : ℝ) * c i)⌋ := by
      omega
    let m : ℤ := ⌊(N : ℝ) * Int.fract ((a.1 : ℝ) * c i)⌋
    have ha1 : (m : ℝ) ≤ (N : ℝ) * Int.fract ((a.1 : ℝ) * c i) := Int.floor_le _
    have ha2 : (N : ℝ) * Int.fract ((a.1 : ℝ) * c i) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hb1 : (m : ℝ) ≤ (N : ℝ) * Int.fract ((b.1 : ℝ) * c i) := by
      simpa [m, hfl_eq] using Int.floor_le ((N : ℝ) * Int.fract ((b.1 : ℝ) * c i))
    have hb2 : (N : ℝ) * Int.fract ((b.1 : ℝ) * c i) < (m : ℝ) + 1 := by
      simp [m, hfl_eq]
    have habs_mul : |(N : ℝ) * (Int.fract ((b.1 : ℝ) * c i) -
        Int.fract ((a.1 : ℝ) * c i))| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hNpos)] at habs_mul
    exact ((lt_div_iff₀' (Nat.cast_pos.mpr hNpos)).mpr habs_mul).trans hNinv
  · simp only [z, hi, mul_one, Int.floor_natCast, q, Int.ofNat_sub hab.le]

private theorem exists_nat_mul_smul_sub_zsmul_mem_nhds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E) (c : ι → ℝ) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ (q : ℕ) (z : ι → ℤ), 1 ≤ q ∧
      (∑ i : ι, (((q : ℝ) * c i - (z i : ℝ)) • v i)) ∈ U ∧
      ∀ i : ι, c i = 1 → z i = (q : ℤ) := by
  let f : (ι → ℝ) → E := fun t ↦ ∑ i : ι, t i • v i
  have hf_cont : Continuous f :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hf0 : f 0 = 0 := by simp [f]
  have hpre : f ⁻¹' U ∈ 𝓝 (0 : ι → ℝ) :=
    hf_cont.continuousAt.preimage_mem_nhds (by simpa [hf0] using hU)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨N, hNpos, hNinv⟩ := exists_nat_inv_lt hδpos
  obtain ⟨q, z, hq, _, hdiff, hza⟩ := exists_dirichlet_approx c hδpos hNpos hNinv
  refine ⟨q, z, hq, hδball ?_, hza⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
  intro i
  simpa [Real.dist_eq] using hdiff i

/-- Every topologically linearly independent subset of a real topological vector space is
additively topologically independent. -/
theorem TopologicallyLinearlyIndependent.topologicallyAddIndependent {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {A : Set E}
    (hA : TopologicallyLinearlyIndependent E A) : TopologicallyAddIndependent E A := by
  refine ⟨hA.1, fun W hW ↦ ?_⟩
  obtain ⟨U, hU, hUw⟩ := hA.witness hW
  refine ⟨U, hU, fun B z hz b ↦ ?_⟩
  have hsum : (∑ a : B, (z a : ℝ) • (a.1 : E)) = ∑ a : B, z a • (a.1 : E) :=
    Finset.sum_congr rfl fun a _ ↦ Int.cast_smul_eq_zsmul ℝ (z a) (a.1 : E)
  have hw := hUw B (fun a ↦ (z a : ℝ)) (hsum ▸ hz) b
  rwa [Int.cast_smul_eq_zsmul ℝ] at hw

/-- Every additively topologically independent subset of a Hausdorff real topological vector space
is linearly independent over `ℝ`. -/
theorem TopologicallyAddIndependent.linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {A : Set E}
    (hA : TopologicallyAddIndependent E A) : LinearIndependent ℝ (Subtype.val : A → E) := by
  rw [linearIndependent_iff']
  intro F r hsum a₀ ha₀
  by_contra hr₀
  have ha₀_ne : (a₀ : E) ≠ 0 := fun h ↦ hA.1 (h ▸ a₀.2)
  have hcompl : ({(a₀ : E)}ᶜ : Set E) ∈ 𝓝 (0 : E) :=
    isOpen_compl_singleton.mem_nhds (Ne.symm ha₀_ne)
  obtain ⟨W, hWopen, hWbal, h0W, hWsub⟩ := exists_open_balanced_nhds_zero hcompl
  obtain ⟨U, hU, hUw⟩ := hA.witness (hWopen.mem_nhds h0W)
  obtain ⟨q, z, hq, hmemU, hza₀⟩ := exists_nat_mul_smul_sub_zsmul_mem_nhds
    (fun a : F ↦ (a.1 : E)) (fun a : F ↦ r a.1 / r a₀) hU
  have hsum_div : (∑ a : F, (r a.1 / r a₀) • (a.1 : E)) = 0 := by
    have heq : (∑ a : F, (r a.1 / r a₀) • (a.1 : E)) =
        (r a₀)⁻¹ • ∑ a : F, r a.1 • (a.1 : E) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, inv_mul_eq_div]
    rw [heq, Finset.univ_eq_attach, Finset.sum_attach F (fun a : A ↦ r a • (a.1 : E)), hsum,
      smul_zero]
  have hsum_int : (∑ a : F, (-z a) • (a.1 : E)) =
      ∑ a : F, (((q : ℝ) * (r a.1 / r a₀) - (z a : ℝ)) • (a.1 : E)) := by
    have h0 : (∑ a : F, ((q : ℝ) * (r a.1 / r a₀)) • (a.1 : E)) = 0 := by
      have heq : (∑ a : F, ((q : ℝ) * (r a.1 / r a₀)) • (a.1 : E)) =
          (q : ℝ) • ∑ a : F, (r a.1 / r a₀) • (a.1 : E) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ (smul_smul (q : ℝ) _ _).symm
      rw [heq, hsum_div, smul_zero]
    have hneg_sum : (∑ a : F, (-z a) • (a.1 : E)) = -∑ a : F, (z a : ℝ) • (a.1 : E) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [neg_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hneg_sum, ← zero_sub (∑ a : F, (z a : ℝ) • (a.1 : E)), ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sub_smul]
  have hw := hUw F (fun a ↦ -z a) (hsum_int ▸ hmemU) ⟨a₀, ha₀⟩
  have hza₀' : z ⟨a₀, ha₀⟩ = q := hza₀ ⟨a₀, ha₀⟩ (div_self hr₀)
  rw [hza₀'] at hw
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hnorm_le : ‖(-(q : ℝ)⁻¹)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hq_pos]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have ha₀_in_W : (a₀ : E) ∈ W := by
    have heq : (a₀ : E) = (-(q : ℝ)⁻¹) • ((-(q : ℤ)) • (a₀ : E)) := by
      rw [neg_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, neg_smul, smul_neg,
        neg_neg, smul_smul, inv_mul_cancel₀ hq_pos.ne', one_smul]
    rw [heq]
    exact hWbal.smul_mem hnorm_le hw
  exact hWsub ha₀_in_W rfl

/-- Any finite linearly independent subset of a Hausdorff real topological vector space is
topologically linearly independent. -/
theorem linearIndependent_topologicallyLinearlyIndependent_of_finite {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {A : Set E} (hfin : A.Finite) (hlin : LinearIndependent ℝ (Subtype.val : A → E)) :
    TopologicallyLinearlyIndependent E A := by
  classical
  refine ⟨fun h0 ↦ hlin.ne_zero ⟨0, h0⟩ rfl, fun W hW ↦ ?_⟩
  by_cases hne : A.Nonempty
  · let _ : Fintype A := hfin.fintype
    let _ : Nonempty A := hne.to_subtype
    let V := Submodule.span ℝ (Set.range (Subtype.val : A → E))
    have hV_eq : V = Submodule.span ℝ A := by
      dsimp only [V]
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    let b : Module.Basis A ℝ V := Module.Basis.span hlin
    have hfin_dim : FiniteDimensional ℝ V := Module.Basis.finiteDimensional_of_finite b
    let e : V ≃L[ℝ] (A → ℝ) := b.equivFun.toContinuousLinearEquiv
    obtain ⟨W₁, hW₁open, hW₁bal, h0W₁, hW₁sub⟩ := exists_open_balanced_nhds_zero hW
    have hW₁nhds : W₁ ∈ 𝓝 (0 : E) := hW₁open.mem_nhds h0W₁
    have hex_δ : ∀ a : A, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ → r • (a : E) ∈ W₁ := by
      intro a
      have hcont : Continuous (fun r : ℝ ↦ r • (a : E)) := continuous_id.smul continuous_const
      have hpre : (fun r : ℝ ↦ r • (a : E)) ⁻¹' W₁ ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (by simpa using hW₁nhds)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hpre
      exact ⟨δ, hδpos, fun r hr ↦ hδ (by simpa [Real.dist_eq] using hr)⟩
    choose δ hδpos hδW using hex_δ
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hδpos a
    let box : Set (A → ℝ) := {f | ∀ a : A, |f a| < δ₀}
    have hbox_open : IsOpen box := by
      have heq : box = ⋂ a : A, (fun f : A → ℝ ↦ f a) ⁻¹' Set.Ioo (-δ₀) δ₀ := by
        ext f
        simp [box, abs_lt]
      rw [heq]
      exact isOpen_iInter_of_finite fun a ↦ isOpen_Ioo.preimage (continuous_apply a)
    have hpreV : IsOpen (e ⁻¹' box) := hbox_open.preimage e.continuous
    rw [isOpen_induced_iff] at hpreV
    obtain ⟨U, hUopen, hUeq⟩ := hpreV
    have h0U : (0 : E) ∈ U := by
      have h0box : (0 : V) ∈ e ⁻¹' box := by simp [box, hδ₀pos]
      rw [← hUeq, Set.mem_preimage] at h0box
      exact h0box
    refine ⟨U, hUopen.mem_nhds h0U, fun F r hr a ↦ hW₁sub (hδW a.1 (r a) ?_)⟩
    let xV : V := ∑ y : F, r y • ⟨(y.1 : E), Submodule.subset_span ⟨y.1, rfl⟩⟩
    have hxV_coe : (xV : E) = ∑ y : F, r y • (y.1 : E) := by
      dsimp only [xV]
      rw [Submodule.coe_sum]
      rfl
    have hxV_mem : xV ∈ e ⁻¹' box := by
      rw [← hUeq, Set.mem_preimage, hxV_coe]
      exact hr
    have he_apply : e xV a.1 = r a := by
      dsimp only [e, xV]
      rw [LinearEquiv.coe_toContinuousLinearEquiv', map_sum, Finset.sum_apply,
        Finset.sum_eq_single a]
      · rw [map_smul, Pi.smul_apply, smul_eq_mul]
        have hba : (⟨(a.1 : E), Submodule.subset_span ⟨a.1, rfl⟩⟩ : V) = b a.1 :=
          Subtype.ext (Module.Basis.coe_span_apply hlin a.1).symm
        simp [hba, Module.Basis.equivFun_self]
      · intro y _ hya
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        have hby : (⟨(y.1 : E), Submodule.subset_span ⟨y.1, rfl⟩⟩ : V) = b y.1 :=
          Subtype.ext (Module.Basis.coe_span_apply hlin y.1).symm
        have hne_idx : y.1 ≠ a.1 := fun h ↦ hya (Subtype.ext h)
        simp [hby, Module.Basis.equivFun_self, hne_idx]
      · intro ha_not
        exact absurd (Finset.mem_univ a) ha_not
    rw [← he_apply]
    exact lt_of_lt_of_le (hxV_mem a.1) (Finset.inf'_le δ (Finset.mem_univ a.1))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨Set.univ, Filter.univ_mem, fun F _ _ a ↦ absurd a.1.2 (Set.notMem_empty _)⟩

/-- In a Hausdorff real topological vector space, if `A` is finite, then topological linear
independence, additive topological independence, and `ℝ`-linear independence are equivalent. -/
theorem finite_topologicallyLinearlyIndependent_tfae {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {A : Set E} (hfin : A.Finite) :
    List.TFAE
      [ TopologicallyLinearlyIndependent E A
      , TopologicallyAddIndependent E A
      , LinearIndependent ℝ (Subtype.val : A → E) ] := by
  tfae_have 1 → 2 := TopologicallyLinearlyIndependent.topologicallyAddIndependent
  tfae_have 2 → 3 := TopologicallyAddIndependent.linearIndependent
  tfae_have 3 → 1 := linearIndependent_topologicallyLinearlyIndependent_of_finite hfin
  tfae_finish

end Lemma33

/-! ### 2. Invariant Linear Spans of Minimal and Kalton Direct Sum Subsets -/

section InvariantLinearSpan

private theorem span_subset_closure_of_addSubgroup_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {U : Set E}
    (hU_bal : Balanced ℝ U) {S : Set E} (hS : (AddSubgroup.closure S : Set E) ⊆ U) :
    (Submodule.span ℝ S : Set E) ⊆ closure U := by
  intro x hx
  rw [SetLike.mem_coe, Submodule.mem_span_set'] at hx
  obtain ⟨m, r, s, rfl⟩ := hx
  rw [mem_closure_iff_nhds_zero]
  intro O hO
  let g : (Fin m → ℝ) → E := fun q ↦ ∑ i : Fin m, (q i - r i) • (s i : E)
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).sub continuous_const).smul continuous_const
  have hgr : g r = 0 := by simp [g]
  have hpre : g ⁻¹' O ∈ 𝓝 r :=
    hg_cont.continuousAt.preimage_mem_nhds (by simpa [hgr] using hO)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨N, hNpos, hNinv⟩ := exists_nat_inv_lt hδpos
  let z : Fin m → ℤ := fun i ↦ ⌊(N : ℝ) * r i⌋
  let y : E := ∑ i : Fin m, z i • (s i : E)
  have hyU : y ∈ U :=
    hS (AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (s i).2) (z i))
  let u : E := (N : ℝ)⁻¹ • y
  have huU : u ∈ U := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hnorm : ‖((N : ℝ)⁻¹)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (Nat.cast_pos.mpr hNpos)]
      exact inv_le_one_of_one_le₀ hN1
    exact hU_bal.smul_mem hnorm hyU
  refine ⟨u, huU, ?_⟩
  have hux : u - ∑ i : Fin m, r i • (s i : E) = g (fun i ↦ (z i : ℝ) / (N : ℝ)) := by
    dsimp only [u, y, g]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul, inv_mul_eq_div]
  rw [hux]
  refine hδball ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
  intro i
  rw [Real.dist_eq]
  have h1 : (z i : ℝ) ≤ (N : ℝ) * r i := Int.floor_le _
  have h2 : (N : ℝ) * r i < (z i : ℝ) + 1 := Int.lt_floor_add_one _
  have habs_num : |(z i : ℝ) - (N : ℝ) * r i| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hdiv : |(z i : ℝ) / (N : ℝ) - r i| < 1 / (N : ℝ) := by
    have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have heq : (z i : ℝ) / (N : ℝ) - r i = ((z i : ℝ) - (N : ℝ) * r i) / (N : ℝ) := by
      field_simp [hNpos_real.ne']
    rw [heq, abs_div, abs_of_pos hNpos_real]
    exact (div_lt_div_iff_of_pos_right hNpos_real).mpr habs_num
  exact hdiv.trans hNinv

private theorem closure_subset_add_of_nhds_zero {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {U : Set E} (hU_nhds : U ∈ 𝓝 (0 : E)) :
    closure U ⊆ U + U := by
  intro x hx
  rw [mem_closure_iff_nhds_zero] at hx
  obtain ⟨u, huU, hux⟩ := hx (-U) (neg_mem_nhds_zero E hU_nhds)
  have hu' : x - u ∈ U := by simpa using hux
  have hx_eq : x = (x - u) + u := (sub_add_cancel x u).symm
  exact hx_eq ▸ Set.add_mem_add hu' huU

/-- If `A` is both additively topologically independent and additively absolutely Cauchy summable
in a Hausdorff real topological vector space `E`, then `A` is minimal (`MinimalSet E A`). -/
theorem minimalSet_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {A : Set E} (hind : TopologicallyAddIndependent E A)
    (hacs : AbsolutelyCauchyAddSummable E A) : MinimalSet E A := by
  classical
  intro a₀ ha₀ hcl
  have ha₀_ne : a₀ ≠ 0 := fun h ↦ hind.1 (h ▸ ha₀)
  have hcompl : ({a₀}ᶜ : Set E) ∈ 𝓝 (0 : E) :=
    isOpen_compl_singleton.mem_nhds (Ne.symm ha₀_ne)
  obtain ⟨W, hWopen, hWbal, h0W, hWsub⟩ := exists_open_balanced_nhds_zero hcompl
  obtain ⟨U, hU, hUw⟩ := hind.witness (hWopen.mem_nhds h0W)
  obtain ⟨U₁, hU₁, hU₁add⟩ := exists_nhds_half_neg hU
  obtain ⟨U₂, hU₂, hU₂add⟩ := exists_nhds_half_neg hU₁
  obtain ⟨U₃, hU₃open, hU₃bal, h0U₃, hU₃sub⟩ := exists_open_balanced_nhds_zero hU₂
  have hU₃nhds : U₃ ∈ 𝓝 (0 : E) := hU₃open.mem_nhds h0U₃
  obtain ⟨F, _, hFU₃⟩ := hacs U₃ hU₃nhds
  have hspan_diff : (Submodule.span ℝ (A \ (F : Set E)) : Set E) ⊆ U₁ := by
    intro z hz
    have hcl_z := span_subset_closure_of_addSubgroup_subset hU₃bal hFU₃ hz
    obtain ⟨u, hu, v, hv, rfl⟩ := closure_subset_add_of_nhds_zero hU₃nhds hcl_z
    have hv' : -v ∈ U₂ := by
      have heq : -v = (-1 : ℝ) • v := (neg_one_smul ℝ v).symm
      exact hU₃sub (heq ▸ hU₃bal.smul_mem (by norm_num) hv)
    simpa only [sub_neg_eq_add] using hU₂add u (hU₃sub hu) (-v) hv'
  let F₀ : Finset A := F.preimage Subtype.val Subtype.coe_injective.injOn
  let F' : Finset A := F₀.erase ⟨a₀, ha₀⟩
  let g : (F' → ℝ) → E := fun c ↦ ∑ j : F', c j • (j.1 : E)
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hg0 : g 0 = 0 := by simp [g]
  have hpre_g : g ⁻¹' U₃ ∈ 𝓝 (0 : F' → ℝ) :=
    hg_cont.continuousAt.preimage_mem_nhds (by simpa [hg0] using hU₃nhds)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hpre_g
  obtain ⟨N, hNpos, hNinv⟩ := exists_nat_inv_lt hδpos
  let Q : ℕ := N ^ F'.card + 1
  have hV_all : ∀ k : ℕ, {x : E | (k : ℝ) • x ∈ U₃} ∈ 𝓝 (0 : E) := fun k ↦
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU₃nhds)
  let V₀ : Set E := ⋂ k : Fin (Q + 1), {x : E | (k.1 : ℝ) • x ∈ U₃}
  have hV₀_nhds : V₀ ∈ 𝓝 (0 : E) := Filter.iInter_mem.mpr fun k ↦ hV_all k.1
  rw [mem_closure_iff_nhds_zero] at hcl
  obtain ⟨y, hy_span, hy_nhds⟩ := hcl V₀ hV₀_nhds
  have hy_split : ∃ (r : F' → ℝ) (y_tail : E),
      y_tail ∈ Submodule.span ℝ (A \ (F : Set E)) ∧
      y = (∑ j : F', r j • (j.1 : E)) + y_tail := by
    rw [SetLike.mem_coe, Submodule.mem_span_iff_exists_finset_subset] at hy_span
    obtain ⟨c, G, hGA, _, rfl⟩ := hy_span
    have hG_sub : ∀ b ∈ G, b ∈ A \ {a₀} := fun b hb ↦ hGA hb
    let r : F' → ℝ := fun j ↦ if (j.1 : E) ∈ G then c j.1 else 0
    let y_tail : E := ∑ b ∈ G.filter (· ∉ F), c b • b
    have hy_tail_mem : y_tail ∈ Submodule.span ℝ (A \ (F : Set E)) :=
      Submodule.sum_mem _ fun b hb ↦
        Submodule.smul_mem _ (c b) (Submodule.subset_span
          ⟨(hG_sub b (Finset.mem_filter.mp hb).1).1, (Finset.mem_filter.mp hb).2⟩)
    refine ⟨r, y_tail, hy_tail_mem, ?_⟩
    have hsplitG : (∑ b ∈ G, c b • b) =
        (∑ b ∈ G.filter (· ∈ F), c b • b) + ∑ b ∈ G.filter (· ∉ F), c b • b :=
      (Finset.sum_filter_add_sum_filter_not G (· ∈ F) (fun b ↦ c b • b)).symm
    rw [hsplitG]
    congr 1
    have hfilter_eq : (∑ j : F', r j • (j.1 : E)) =
        ∑ j ∈ F'.filter (fun a : A ↦ (a : E) ∈ G), c j • (j : E) := by
      have hite : (fun j : F' ↦ r j • (j.1 : E)) =
          fun j : F' ↦ if (j.1 : E) ∈ G then c j.1 • (j.1 : E) else 0 := by
        ext j
        dsimp only [r]
        split_ifs <;> simp
      rw [hite, ← Finset.sum_filter (p := fun j : F' ↦ (j.1 : E) ∈ G)
        (f := fun j : F' ↦ c j.1 • (j.1 : E))]
      rw [← Finset.sum_attach (F'.filter (fun a : A ↦ (a : E) ∈ G))
        (fun a : A ↦ c a • (a : E))]
      have hsub_eq : Finset.univ.filter (fun j : F' ↦ (j.1 : E) ∈ G) =
          (F'.filter (fun a : A ↦ (a : E) ∈ G)).attach.map
            ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
              fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩ := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hjG ↦ ⟨⟨j, Finset.mem_filter.mpr ⟨hj, hjG⟩⟩, rfl⟩,
          fun ⟨x, hx⟩ ↦ (Subtype.mk.inj hx) ▸ (Finset.mem_filter.mp x.2).2⟩
      rw [hsub_eq, Finset.sum_map]
      rfl
    rw [hfilter_eq]
    refine (Finset.sum_bij (s := F'.filter (fun a : A ↦ (a : E) ∈ G))
      (t := G.filter (· ∈ F)) (fun a _ ↦ (a : E)) (fun a ha ↦ by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨ha.2, Finset.mem_preimage.mp (Finset.mem_of_mem_erase ha.1)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ by
        rw [Finset.mem_filter] at hb
        refine ⟨⟨b, (hG_sub b hb.1).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ (hG_sub b hb.1).2 (congrArg Subtype.val h),
            Finset.mem_preimage.mpr hb.2⟩, hb.1⟩, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  obtain ⟨r, y_tail, hy_tail, rfl⟩ := hy_split
  obtain ⟨q, z, hq_pos, hq_le_pow, hdiff, _⟩ := exists_dirichlet_approx r hδpos hNpos hNinv
  have hq_le : q ≤ Q := le_trans hq_le_pow (by simp [Q])
  have ht1 : (∑ j : F', (((q : ℝ) * r j - (z j : ℝ)) • (j.1 : E))) ∈ U₃ := by
    refine hδball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
    intro j
    simpa [Real.dist_eq] using hdiff j
  have ht2 : (q : ℝ) • y_tail ∈ U₁ :=
    hspan_diff (Submodule.smul_mem _ (q : ℝ) hy_tail)
  have ht3 : (q : ℝ) • (a₀ - ((∑ j : F', r j • (j.1 : E)) + y_tail)) ∈ U₃ := by
    have hmem_k := Set.mem_iInter.mp hy_nhds ⟨q, Nat.lt_succ_of_le hq_le⟩
    change (q : ℝ) • (((∑ j : F', r j • (j.1 : E)) + y_tail) - a₀) ∈ U₃ at hmem_k
    have hneg : -((q : ℝ) • (((∑ j : F', r j • (j.1 : E)) + y_tail) - a₀)) ∈ U₃ := by
      have heq : -((q : ℝ) • (((∑ j : F', r j • (j.1 : E)) + y_tail) - a₀)) =
          (-1 : ℝ) • ((q : ℝ) • (((∑ j : F', r j • (j.1 : E)) + y_tail) - a₀)) :=
        (neg_one_smul ℝ _).symm
      rw [heq]
      exact hU₃bal.smul_mem (by norm_num) hmem_k
    have hident : (q : ℝ) • (a₀ - ((∑ j : F', r j • (j.1 : E)) + y_tail)) =
        -((q : ℝ) • (((∑ j : F', r j • (j.1 : E)) + y_tail) - a₀)) := by
      rw [← smul_neg, neg_sub]
    exact hident ▸ hneg
  have hsum_U : (q : ℤ) • a₀ + ∑ j : F', (-z j) • (j.1 : E) ∈ U := by
    have hident : (q : ℤ) • a₀ + ∑ j : F', (-z j) • (j.1 : E) =
        ((∑ j : F', (((q : ℝ) * r j - (z j : ℝ)) • (j.1 : E))) +
          (q : ℝ) • (a₀ - ((∑ j : F', r j • (j.1 : E)) + y_tail))) + (q : ℝ) • y_tail := by
      have h1 : (∑ j : F', (((q : ℝ) * r j - (z j : ℝ)) • (j.1 : E))) =
          (q : ℝ) • (∑ j : F', r j • (j.1 : E)) - ∑ j : F', (z j : ℝ) • (j.1 : E) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_smul, smul_smul]
      rw [h1, smul_sub, smul_add, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
      have h2 : (∑ j : F', (-z j) • (j.1 : E)) = -∑ j : F', (z j : ℝ) • (j.1 : E) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      rw [h2]
      abel
    rw [hident]
    let t₁ := ∑ j : F', (((q : ℝ) * r j - (z j : ℝ)) • (j.1 : E))
    let t₃ := (q : ℝ) • (a₀ - ((∑ j : F', r j • (j.1 : E)) + y_tail))
    have ht₃' : -t₃ ∈ U₂ := by
      have heq : -t₃ = (-1 : ℝ) • t₃ := (neg_one_smul ℝ _).symm
      exact hU₃sub (heq ▸ hU₃bal.smul_mem (by norm_num) ht3)
    have h13 : t₁ + t₃ ∈ U₁ := by
      simpa only [sub_neg_eq_add] using hU₂add t₁ (hU₃sub ht1) (-t₃) ht₃'
    have hneg2 : -((q : ℝ) • y_tail) ∈ U₁ := by
      have hcl_z := span_subset_closure_of_addSubgroup_subset hU₃bal hFU₃
        (Submodule.smul_mem _ (-(q : ℝ)) hy_tail)
      obtain ⟨u, hu, v, hv, huv⟩ := closure_subset_add_of_nhds_zero hU₃nhds hcl_z
      have hv' : -v ∈ U₂ := by
        have heq : -v = (-1 : ℝ) • v := (neg_one_smul ℝ v).symm
        exact hU₃sub (heq ▸ hU₃bal.smul_mem (by norm_num) hv)
      have huv' : -((q : ℝ) • y_tail) = u - (-v) := by
        rw [sub_neg_eq_add]
        calc
          -((q : ℝ) • y_tail) = (-(q : ℝ)) • y_tail := (neg_smul _ _).symm
          _ = u + v := huv.symm
      exact huv' ▸ hU₂add u (hU₃sub hu) (-v) hv'
    simpa only [sub_neg_eq_add] using hU₁add (t₁ + t₃) h13 (-((q : ℝ) • y_tail)) hneg2
  let B : Finset A := insert ⟨a₀, ha₀⟩ F'
  have ha₀_not : (⟨a₀, ha₀⟩ : A) ∉ F' := Finset.notMem_erase ⟨a₀, ha₀⟩ F₀
  let eB : Option F' ≃ B :=
    { toFun := fun o ↦ match o with
        | none => ⟨⟨a₀, ha₀⟩, Finset.mem_insert_self _ F'⟩
        | some j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      invFun := fun b ↦
        if h : b.1 = ⟨a₀, ha₀⟩ then none
        else some ⟨b.1, Finset.mem_of_mem_insert_of_ne b.2 h⟩
      left_inv := fun o ↦ by
        rcases o with _ | j
        · simp
        · have hj : j.1 ≠ ⟨a₀, ha₀⟩ := fun h ↦ ha₀_not (h ▸ j.2)
          simp [hj]
      right_inv := fun b ↦ by
        by_cases h : b.1 = ⟨a₀, ha₀⟩
        · simp [h, Subtype.ext_iff]
        · simp [h] }
  let zB : B → ℤ := fun b ↦ match eB.symm b with
    | none => (q : ℤ)
    | some j => -z j
  have hsumB : (∑ b : B, zB b • (b.1 : E)) = (q : ℤ) • a₀ + ∑ j : F', (-z j) • (j.1 : E) := by
    rw [← Fintype.sum_equiv eB (fun x : Option F' ↦ zB (eB x) • ((eB x : A) : E))
      (fun b : B ↦ zB b • (b.1 : E)) (fun _ ↦ rfl), Fintype.sum_option]
    have hnone : zB (eB none) • ((eB none : A) : E) = (q : ℤ) • a₀ := by simp [zB, eB]
    rw [hnone]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : zB (eB (some j)) = -z j := by simp [zB]
    have hval : ((eB (some j) : A) : E) = (j.1 : E) := rfl
    rw [hj, hval]
  have hw := hUw B zB (hsumB ▸ hsum_U) (eB none)
  have hterm : zB (eB none) • ((eB none : A) : E) = (q : ℤ) • a₀ := by simp [zB, eB]
  rw [hterm] at hw
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hnorm_le : ‖((q : ℝ)⁻¹)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hq_real_pos]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hq_pos)
  have ha₀_W : a₀ ∈ W := by
    have heq : a₀ = (q : ℝ)⁻¹ • ((q : ℤ) • a₀) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul, inv_mul_cancel₀ hq_real_pos.ne',
        one_smul]
    rw [heq]
    exact hWbal.smul_mem hnorm_le hw
  exact hWsub ha₀_W rfl

/-- Every minimal subset of a real topological vector space is linearly independent over `ℝ`. -/
theorem MinimalSet.linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {A : Set E} (hA : MinimalSet E A) :
    LinearIndependent ℝ (Subtype.val : A → E) := by
  classical
  rw [linearIndependent_iff']
  intro F r hsum a₀ ha₀
  by_contra hr₀
  have ha₀_eq : (a₀ : E) =
      ∑ a ∈ F.erase a₀, (-(r a / r a₀)) • (a : E) := by
    have hsplit := Finset.add_sum_erase F (fun a : A ↦ r a • (a : E)) ha₀
    rw [hsum] at hsplit
    have hneg : r a₀ • (a₀ : E) = -∑ a ∈ F.erase a₀, r a • (a : E) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hsmul : (a₀ : E) = (r a₀)⁻¹ • (r a₀ • (a₀ : E)) := by
      rw [smul_smul, inv_mul_cancel₀ hr₀, one_smul]
    rw [hsmul, hneg, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, inv_mul_eq_div, neg_smul]
  have hmem_span : (a₀ : E) ∈ Submodule.span ℝ (A \ {(a₀ : E)}) := by
    have hsub : ∑ a ∈ F.erase a₀, (-(r a / r a₀)) • (a : E) ∈
        Submodule.span ℝ (A \ {(a₀ : E)}) := by
      refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨a.2, fun h ↦ ?_⟩
      rw [Set.mem_singleton_iff] at h
      exact (Finset.mem_erase.mp ha).1 (Subtype.ext h)
    exact ha₀_eq ▸ hsub
  exact hA a₀.1 a₀.2 (subset_closure hmem_span)

/-- Every minimal subset of a topological vector space avoids `0`. -/
theorem MinimalSet.not_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {A : Set E} (hA : MinimalSet E A) : (0 : E) ∉ A := fun h0 ↦
  hA 0 h0 (subset_closure (Submodule.span ℝ (A \ {0})).zero_mem)

/-- If `A` is both additively absolutely Cauchy summable and minimal in a real topological vector
space `E`, then `Submodule.span ℝ A` is canonically topologically isomorphic to
`TychonoffDirectSum A (fun _ ↦ ℝ)`. -/
noncomputable def spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (A : Set E) (hacs : AbsolutelyCauchyAddSummable E A)
    (hmin : MinimalSet E A) :
    TychonoffDirectSum A (fun _ ↦ ℝ) ≃L[ℝ] Submodule.span ℝ A := by
  classical
  have hlin : LinearIndependent ℝ (Subtype.val : A → E) := hmin.linearIndependent
  have hspan_eq : Submodule.span ℝ (Set.range (Subtype.val : A → E)) = Submodule.span ℝ A := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  let toSpan : Submodule.span ℝ A ≃ₗ[ℝ] Submodule.span ℝ (Set.range (Subtype.val : A → E)) :=
    LinearEquiv.ofEq _ _ hspan_eq.symm
  let liftFn : A → (ℝ →ₗ[ℝ] Submodule.span ℝ A) := fun a ↦
    LinearMap.toSpanSingleton ℝ (Submodule.span ℝ A) ⟨(a : E), Submodule.subset_span a.2⟩
  let toLM : TychonoffDirectSum A (fun _ ↦ ℝ) →ₗ[ℝ] Submodule.span ℝ A :=
    TychonoffDirectSum.liftLinearMap (R := ℝ) liftFn
  let eAlg : TychonoffDirectSum A (fun _ ↦ ℝ) ≃ₗ[ℝ] Submodule.span ℝ A :=
    { toLinearMap := toLM
      invFun := fun x ↦
        let c := hlin.repr (toSpan x)
        ∑ a ∈ c.support, TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (c a)
      left_inv := fun u ↦ by
        have hrepr : hlin.repr (toSpan (toLM u)) = ∑ a ∈ u.support, Finsupp.single a (u a) := by
          have hcomb : Finsupp.linearCombination ℝ (Subtype.val : A → E)
              (∑ a ∈ u.support, Finsupp.single a (u a)) = (toSpan (toLM u) : E) := by
            rw [map_sum, LinearEquiv.coe_ofEq_apply]
            conv_rhs => rw [TychonoffDirectSum.eq_sum_support u, map_sum]
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finsupp.linearCombination_single]
            dsimp only [toLM]
            rw [TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
            rfl
          exact hlin.repr_eq hcomb
        change (∑ a ∈ (hlin.repr (toSpan (toLM u))).support,
          TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (hlin.repr (toSpan (toLM u)) a)) = u
        rw [hrepr]
        ext b
        rw [TychonoffDirectSum.sum_apply]
        by_cases hb : u b = 0
        · rw [hb]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hab : b ≠ a := fun h ↦ by
            have h0 : (∑ x ∈ u.support, Finsupp.single x (u x)) a = 0 := by
              have happly : (∑ x ∈ u.support, Finsupp.single x (u x)) a =
                  ∑ x ∈ u.support, Finsupp.single x (u x) a := by
                induction u.support using Finset.induction_on with
                | empty => simp
                | insert y s hy ih =>
                  rw [Finset.sum_insert hy, Finset.sum_insert hy, Finsupp.coe_add, Pi.add_apply, ih]
              rw [happly, Finset.sum_eq_single a]
              · rw [Finsupp.single_eq_same, ← h, hb]
              · intro x _ hxa
                exact Finsupp.single_eq_of_ne hxa.symm
              · intro ha_not
                by_contra hzero
                have ha_mem : a ∈ u.support := (TychonoffDirectSum.mem_support_iff u a).mpr (by
                  intro hua; apply hzero; rw [← h, hb, Finsupp.single_eq_same])
                exact ha_not ha_mem
            exact (Finsupp.mem_support_iff.mp ha) h0
          exact TychonoffDirectSum.single_apply_ne hab _
        · have hb_coef : (∑ x ∈ u.support, Finsupp.single x (u x)) b = u b := by
            have happly : (∑ x ∈ u.support, Finsupp.single x (u x)) b =
                ∑ x ∈ u.support, Finsupp.single x (u x) b := by
              induction u.support using Finset.induction_on with
              | empty => simp
              | insert y s hy ih =>
                rw [Finset.sum_insert hy, Finset.sum_insert hy, Finsupp.coe_add, Pi.add_apply, ih]
            rw [happly, Finset.sum_eq_single b]
            · exact Finsupp.single_eq_same
            · intro x _ hxb
              exact Finsupp.single_eq_of_ne hxb.symm
            · intro hb_not
              exact absurd ((TychonoffDirectSum.mem_support_iff u b).mpr hb) hb_not
          have hb_mem : b ∈ (∑ x ∈ u.support, Finsupp.single x (u x)).support := by
            rw [Finsupp.mem_support_iff, hb_coef]
            exact hb
          rw [Finset.sum_eq_single b]
          · rw [hb_coef, TychonoffDirectSum.single_apply_same]
          · intro a _ hab
            exact TychonoffDirectSum.single_apply_ne hab.symm _
          · intro hb_not
            exact absurd hb_mem hb_not
      right_inv := fun x ↦ by
        refine Subtype.ext ?_
        let c := hlin.repr (toSpan x)
        change ((toLM (∑ a ∈ c.support,
          TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (c a)) : Submodule.span ℝ A) : E) = x.1
        rw [map_sum, Submodule.coe_sum]
        have hsum : (∑ a ∈ c.support,
            ((toLM (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (c a)) :
              Submodule.span ℝ A) : E)) =
            Finsupp.linearCombination ℝ (Subtype.val : A → E) c := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [toLM]
          rw [TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
          rfl
        rw [hsum, hlin.linearCombination_repr (toSpan x)]
        rfl }
  have heAlg_single : ∀ (a : A) (r : ℝ),
      eAlg (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a r) =
        r • ⟨(a : E), Submodule.subset_span a.2⟩ := by
    intro a r
    change toLM (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a r) = _
    dsimp only [toLM]
    rw [TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
    rfl
  have hcont_to : Continuous eAlg := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    have hx₀ : 𝓝 x₀ = Filter.map (fun y ↦ x₀ + y) (𝓝 (0 : TychonoffDirectSum A (fun _ ↦ ℝ))) := by
      simpa only [add_zero] using (map_add_left_nhds x₀ 0).symm
    rw [ContinuousAt, hx₀, Filter.tendsto_map'_iff]
    have hcomp : (eAlg ∘ fun y ↦ x₀ + y) = fun y ↦ eAlg x₀ + eAlg y :=
      funext fun y ↦ map_add eAlg x₀ y
    rw [hcomp]
    have h0 : Tendsto eAlg (𝓝 (0 : TychonoffDirectSum A (fun _ ↦ ℝ)))
        (𝓝 (0 : Submodule.span ℝ A)) := by
      intro V hV
      rw [nhds_subtype_eq_comap, ZeroMemClass.coe_zero, Filter.mem_comap] at hV
      obtain ⟨W, hW, hWV⟩ := hV
      obtain ⟨U₁, hU₁open, hU₁bal, h0U₁, hU₁sub⟩ := exists_open_balanced_nhds_zero hW
      have hU₁nhds : U₁ ∈ 𝓝 (0 : E) := hU₁open.mem_nhds h0U₁
      obtain ⟨U₂, hU₂, hU₂add⟩ := exists_nhds_half_neg hU₁nhds
      obtain ⟨U₃, hU₃, hU₃add⟩ := exists_nhds_half_neg hU₂
      obtain ⟨U₄, hU₄open, hU₄bal, h0U₄, hU₄sub⟩ := exists_open_balanced_nhds_zero hU₃
      have hU₄nhds : U₄ ∈ 𝓝 (0 : E) := hU₄open.mem_nhds h0U₄
      obtain ⟨F, _, hFU₄⟩ := hacs U₄ hU₄nhds
      have hspan_diff : (Submodule.span ℝ (A \ (F : Set E)) : Set E) ⊆ U₂ := by
        intro z hz
        have hcl_z := span_subset_closure_of_addSubgroup_subset hU₄bal hFU₄ hz
        obtain ⟨u, hu, v, hv, rfl⟩ := closure_subset_add_of_nhds_zero hU₄nhds hcl_z
        have hv' : -v ∈ U₃ := by
          have heq : -v = (-1 : ℝ) • v := (neg_one_smul ℝ v).symm
          exact hU₄sub (heq ▸ hU₄bal.smul_mem (by norm_num) hv)
        simpa only [sub_neg_eq_add] using hU₃add u (hU₄sub hu) (-v) hv'
      let F₀ : Finset A := F.preimage Subtype.val Subtype.coe_injective.injOn
      let g : (F₀ → ℝ) → E := fun c ↦ ∑ a : F₀, c a • (a.1 : E)
      have hg_cont : Continuous g :=
        continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).smul continuous_const
      have hg0 : g 0 = 0 := by simp [g]
      have hpre_g : g ⁻¹' U₂ ∈ 𝓝 (0 : F₀ → ℝ) :=
        hg_cont.continuousAt.preimage_mem_nhds (by simpa [hg0] using hU₂)
      obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hpre_g
      rw [Filter.mem_map, TychonoffDirectSum.nhds_zero_iff]
      refine ⟨F₀, fun _ ↦ Metric.ball 0 δ, fun _ _ ↦ Metric.ball_mem_nhds 0 hδpos,
        fun u hu ↦ hWV (hU₁sub ?_)⟩
      have hu_eq : u = ∑ a ∈ u.support, TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (u a) :=
        TychonoffDirectSum.eq_sum_support u
      have hcoe_u : (eAlg u : E) = ∑ a ∈ u.support, u a • (a : E) := by
        conv_lhs => rw [hu_eq, map_sum]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [heAlg_single]
        rfl
      have hsplit : (∑ a ∈ u.support, u a • (a : E)) =
          (∑ a ∈ u.support ∩ F₀, u a • (a : E)) + ∑ a ∈ u.support \ F₀, u a • (a : E) :=
        (Finset.sum_inter_add_sum_sdiff u.support F₀ (fun a : A ↦ u a • (a : E))).symm
      change (eAlg u : E) ∈ U₁
      rw [hcoe_u, hsplit]
      have ht1_u : (∑ a ∈ u.support ∩ F₀, u a • (a : E)) ∈ U₂ := by
        let c : F₀ → ℝ := fun a ↦ if a.1 ∈ u.support then u a.1 else 0
        have hc_sum : (∑ a ∈ u.support ∩ F₀, u a • (a : E)) = g c := by
          dsimp only [g, c]
          have hite : (fun a : F₀ ↦ (if a.1 ∈ u.support then u a.1 else 0) • (a.1 : E)) =
              fun a : F₀ ↦ if a.1 ∈ u.support then u a.1 • (a.1 : E) else 0 := by
            ext a
            split_ifs <;> simp
          rw [hite, ← Finset.sum_filter (p := fun a : F₀ ↦ a.1 ∈ u.support)
            (f := fun a : F₀ ↦ u a.1 • (a.1 : E))]
          refine (Finset.sum_bij (s := Finset.univ.filter (fun a : F₀ ↦ a.1 ∈ u.support))
            (t := u.support ∩ F₀) (fun a _ ↦ (a : A)) (fun a ha ↦ by
              rw [Finset.mem_filter] at ha
              exact Finset.mem_inter.mpr ⟨ha.2, a.2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ by
              rw [Finset.mem_inter] at ha
              exact ⟨⟨a, ha.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hc_sum]
        refine hδball ?_
        rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
        intro a
        dsimp only [c]
        split_ifs with ha
        · exact hu a.1 a.2
        · simpa using hδpos
      have ht2_u : -(∑ a ∈ u.support \ F₀, u a • (a : E)) ∈ U₂ := by
        refine hspan_diff (Submodule.neg_mem _ (Submodule.sum_mem _ fun a ha ↦
          Submodule.smul_mem _ (u a) ?_))
        rw [Finset.mem_sdiff] at ha
        exact Submodule.subset_span ⟨a.2, fun haF ↦ ha.2 (Finset.mem_preimage.mpr haF)⟩
      simpa only [sub_neg_eq_add] using
        hU₂add (∑ a ∈ u.support ∩ F₀, u a • (a : E)) ht1_u
          (-(∑ a ∈ u.support \ F₀, u a • (a : E))) ht2_u
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hcont_inv : Continuous eAlg.symm := by
    rw [TychonoffDirectSum.continuous_iff]
    intro a₀
    let φ : Submodule.span ℝ A →ₗ[ℝ] ℝ :=
      (TychonoffDirectSum.projL (R := ℝ) (A := fun _ : A ↦ ℝ) a₀).toLinearMap.comp
        eAlg.symm.toLinearMap
    change Continuous φ
    rw [LinearMap.continuous_iff_isClosed_ker]
    refine isClosed_iff_clusterPt.mpr fun x hx ↦ ?_
    have hx_cl : x ∈ (LinearMap.ker φ).topologicalClosure := by
      change x ∈ closure (LinearMap.ker φ : Set (Submodule.span ℝ A))
      exact mem_closure_iff_clusterPt.mpr hx
    by_contra hx_ker
    have hφx : φ x ≠ 0 := LinearMap.mem_ker.not.mp hx_ker
    let a₀V : Submodule.span ℝ A := ⟨(a₀ : E), Submodule.subset_span a₀.2⟩
    have hφa₀ : φ a₀V = 1 := by
      have ha₀_eq : a₀V = eAlg (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a₀ (1 : ℝ)) := by
        rw [heAlg_single, one_smul]
      dsimp only [φ]
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ha₀_eq, eAlg.symm_apply_apply,
        ContinuousLinearMap.coe_coe, TychonoffDirectSum.projL_apply,
        TychonoffDirectSum.single_apply_same]
    have hdiff_ker : a₀V - (φ x)⁻¹ • x ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hφa₀, smul_eq_mul, inv_mul_cancel₀ hφx, sub_self]
    have ha₀_cl : a₀V ∈ (LinearMap.ker φ).topologicalClosure := by
      have heq : a₀V = (a₀V - (φ x)⁻¹ • x) + (φ x)⁻¹ • x := (sub_add_cancel a₀V _).symm
      rw [heq]
      exact Submodule.add_mem _ (Submodule.le_topologicalClosure _ hdiff_ker)
        (Submodule.smul_mem _ _ hx_cl)
    have himg : (Subtype.val : Submodule.span ℝ A → E) ''
        (LinearMap.ker φ : Set (Submodule.span ℝ A)) ⊆
        (Submodule.span ℝ (A \ {(a₀ : E)}) : Set E) := by
      rintro _ ⟨y, hy, rfl⟩
      let u := eAlg.symm y
      have hu_eq : y = eAlg u := (eAlg.apply_symm_apply y).symm
      have hua₀ : u a₀ = 0 := by
        have hy' : φ y = 0 := LinearMap.mem_ker.mp hy
        dsimp only [φ] at hy'
        rw [LinearMap.comp_apply] at hy'
        exact hy'
      have hu_sup : u = ∑ a ∈ u.support, TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a (u a) :=
        TychonoffDirectSum.eq_sum_support u
      have hy_coe : (y : E) = ∑ a ∈ u.support, u a • (a : E) := by
        conv_lhs => rw [hu_eq, hu_sup, map_sum]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [heAlg_single]
        rfl
      rw [hy_coe]
      refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ (u a) (Submodule.subset_span ?_)
      refine ⟨a.2, fun h ↦ ?_⟩
      rw [Set.mem_singleton_iff] at h
      have haa₀ : a = a₀ := Subtype.ext h
      exact (TychonoffDirectSum.mem_support_iff u a).mp ha (haa₀ ▸ hua₀)
    have ha₀_mem_cl : (a₀ : E) ∈ closure (Submodule.span ℝ (A \ {(a₀ : E)}) : Set E) :=
      closure_mono himg (image_closure_subset_closure_image continuous_subtype_val
        ⟨a₀V, ha₀_cl, rfl⟩)
    exact hmin a₀.1 a₀.2 ha₀_mem_cl
  exact
    { toLinearEquiv := eAlg
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

@[simp]
theorem spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet_single
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (A : Set E) (hacs : AbsolutelyCauchyAddSummable E A)
    (hmin : MinimalSet E A) (a : A) (r : ℝ) :
    ((spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet A hacs hmin
      (TychonoffDirectSum.single a r) : Submodule.span ℝ A) : E) = r • (a : E) := by
  dsimp only [spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet]
  change ((TychonoffDirectSum.liftLinearMap (R := ℝ) _
    (TychonoffDirectSum.single (A := fun _ : A ↦ ℝ) a r) :
    Submodule.span ℝ A) : E) = r • (a : E)
  rw [TychonoffDirectSum.coe_liftLinearMap, TychonoffDirectSum.liftAddHom_single]
  rfl

/-- Whenever `IsAddKaltonDirectSum E A` holds in a Hausdorff real topological vector space `E`
with `(0 : E) ∉ A`, the real linear span `Submodule.span ℝ A` is canonically topologically
isomorphic to `TychonoffDirectSum A (fun _ ↦ ℝ)`. -/
noncomputable def spanContinuousLinearEquiv_of_isAddKaltonDirectSum {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (A : Set E) (h0 : (0 : E) ∉ A) (hK : IsAddKaltonDirectSum E A) :
    TychonoffDirectSum A (fun _ ↦ ℝ) ≃L[ℝ] Submodule.span ℝ A :=
  let h := topologicallyAddIndependent_and_absolutelyCauchyAddSummable_of_isAddKaltonDirectSum h0 hK
  let hmin := minimalSet_of_topologicallyAddIndependent_of_absolutelyCauchyAddSummable h.1 h.2
  spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet A h.2 hmin

@[simp]
theorem spanContinuousLinearEquiv_of_isAddKaltonDirectSum_single {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (A : Set E) (h0 : (0 : E) ∉ A) (hK : IsAddKaltonDirectSum E A) (a : A) (r : ℝ) :
    ((spanContinuousLinearEquiv_of_isAddKaltonDirectSum A h0 hK
      (TychonoffDirectSum.single a r) : Submodule.span ℝ A) : E) = r • (a : E) := by
  dsimp only [spanContinuousLinearEquiv_of_isAddKaltonDirectSum]
  exact spanContinuousLinearEquiv_of_absolutelyCauchyAddSummable_of_minimalSet_single A _ _ a r

end InvariantLinearSpan

end Papers.arxiv_2503_17062

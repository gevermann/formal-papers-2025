module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.GrassmannCounting

import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2.1 Subspace Example and Theorem 2.6 (Blinovsky List-Decoding Bound)

This module formalizes Section 2.2.1–2.2.2 (the subspace example demonstrating that zooming in is
necessary for `j ≥ 3`) and Theorem 2.6 / Section C.2 (Blinovsky's upper bound on the number of
globally consistent linear functions inside a zoomed-in Grassmann graph) of Khot–Minzer–Safra
(Theory of Computing 2025, `toc-v021a010`).

## Main definitions

* `Papers.«toc-v021a010».f2InnerProd`: standard dot product on `F2Vec n`.
* `Papers.«toc-v021a010».subspaceExampleSet`, `Papers.«toc-v021a010».subspaceExampleAssignment`.

## Main results

* `Papers.«toc-v021a010».exists_unique_f2InnerProd`.
* `Papers.«toc-v021a010».subspaceExample_edgeConsistent`,
  `Papers.«toc-v021a010».subspaceExample_global_agreement_le`,
  `Papers.«toc-v021a010».subspaceExample_zoom_agreement_eq` (§2.2.1–2.2.2).
* `Papers.«toc-v021a010».card_zoomAgreement_ge_le` (Theorem 2.6 / §C.2).
-/

public section

namespace Papers.toc_v021a010

open Finset
open scoped BigOperators

/-! ### Section 2.2.1: Subspace example showing zooming in is necessary for `j ≥ 3` -/

/-- The standard `𝔽₂` inner-product linear functional `x ↦ ∑ i, z i * x i`. -/
def f2InnerProd {n : ℕ} (z : F2Vec n) : F2Vec n →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i : Fin n, z i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

/-- Pointwise evaluation of the `𝔽₂` inner-product functional `f2InnerProd z`. -/
theorem f2InnerProd_apply {n : ℕ} (z x : F2Vec n) :
    f2InnerProd z x = ∑ i : Fin n, z i * x i := by
  unfold f2InnerProd; rfl

/-- Every linear functional on `𝔽₂ⁿ` is `f2InnerProd w` for a unique `w : F2Vec n`. -/
theorem exists_unique_f2InnerProd {n : ℕ} (g : F2Vec n →ₗ[ZMod 2] ZMod 2) :
    ∃! w : F2Vec n, g = f2InnerProd w := by
  refine ⟨fun i => g (Pi.single i 1), ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, f2InnerProd, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro w hw
    funext i
    have := congrArg (fun φ => φ (Pi.single i 1)) hw
    simp [f2InnerProd, Pi.single_apply] at this
    exact this.symm

/-- For a fixed nonzero vector `u ∈ 𝔽₂ⁿ`, the kernel of `f2InnerProd u` is a hyperplane
(finrank `n - 1`). -/
private theorem finrank_ker_f2InnerProd {n : ℕ} {u : F2Vec n} (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (f2InnerProd u)) = n - 1 := by
  have hne : f2InnerProd u ≠ 0 := by
    intro h0
    apply hu
    funext i
    have := congrArg (fun φ => φ (Pi.single i 1)) h0
    simpa [f2InnerProd, Pi.single_apply] using this
  have hrg : LinearMap.range (f2InnerProd u) = ⊤ := by
    obtain ⟨x, hx⟩ : ∃ x, f2InnerProd u x ≠ 0 := by
      by_contra h; push Not at h; exact hne (LinearMap.ext h)
    have hx1 : f2InnerProd u x = 1 := by
      have : f2InnerProd u x = 0 ∨ f2InnerProd u x = 1 := by
        generalize f2InnerProd u x = c
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact this.resolve_left hx
    rw [eq_top_iff]
    intro c _
    exact ⟨c • x, by rw [map_smul, hx1, smul_eq_mul, mul_one]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (f2InnerProd u)
  rw [hrg, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  omega

/-- Fraction of `ℓ`-subspaces `L` containing a `q`-subspace `Q` that lie inside a hyperplane
`H` (when `Q ≤ H`) is at most `2 ^ (q - ℓ)`. -/
private theorem card_zoom_in_hyperplane_le {n ℓ q : ℕ} {Q H : Submodule (ZMod 2) (F2Vec n)}
    (hq : Module.finrank (ZMod 2) Q = q) (hH : Module.finrank (ZMod 2) H = n - 1)
    (hQH : Q ≤ H) (hqℓ : q ≤ ℓ) (hℓn : ℓ ≤ n)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1 ∧ L.1 ≤ H]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1] :
    ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1 ∧
      L.1 ≤ H).card : ℝ) ≤
      (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) *
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q ≤ L.1).card : ℝ) := by
  classical
  have hn_rk : Module.finrank (ZMod 2) (F2Vec n) = n := by
    rw [Module.finrank_fin_fun]
  have hden := card_zoomSet_eq_qBinom Q hq hqℓ (hn_rk.symm ▸ hℓn)
  rw [ZMod.card, hn_rk] at hden
  -- `L` with `Q ≤ L ≤ H` correspond bijectively to `ℓ`-subspaces of `H` containing `Q.comap
  -- H.subtype`.
  have hnum_card :
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1 ∧ L.1 ≤ H).card =
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) H ℓ =>
          Q.comap H.subtype ≤ L.1).card := by
    refine Finset.card_bij
      (fun L hL => ⟨L.1.comap H.subtype, by
        have hle := (Finset.mem_filter.1 hL).2.2
        have heq : (L.1.comap H.subtype).map H.subtype = L.1 :=
          Submodule.map_comap_eq_of_le (by simpa using hle)
        rw [← finrank_map_of_injective (Submodule.injective_subtype H), heq, L.2]⟩)
      (fun L hL => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun x hx => (Finset.mem_filter.1 hL).2.1 hx⟩)
      (fun L₁ hL₁ L₂ hL₂ h => by
        have h1 := congrArg (fun x : GrassmannVertex (ZMod 2) H ℓ => x.1.map H.subtype) h
        dsimp at h1
        rw [Submodule.map_comap_eq_of_le (by simpa using (Finset.mem_filter.1 hL₁).2.2),
          Submodule.map_comap_eq_of_le (by simpa using (Finset.mem_filter.1 hL₂).2.2)] at h1
        exact Subtype.ext h1)
      (fun L hL =>
        ⟨⟨L.1.map H.subtype, by
          rw [finrank_map_of_injective (Submodule.injective_subtype H), L.2]⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun x hx => ⟨⟨x, hQH hx⟩, (Finset.mem_filter.1 hL).2 hx, rfl⟩,
            by rintro x ⟨y, _, rfl⟩; exact y.2⟩,
          by ext x; simp⟩)
  rw [hnum_card, hden]
  have hQ'_rk : Module.finrank (ZMod 2) (Q.comap H.subtype) = q := by
    have heq : (Q.comap H.subtype).map H.subtype = Q :=
      Submodule.map_comap_eq_of_le (by simpa using hQH)
    rw [← finrank_map_of_injective (Submodule.injective_subtype H), heq, hq]
  rcases eq_or_lt_of_le hℓn with rfl | hℓ_lt
  · -- `ℓ = n`, while `dim H = n - 1`: zero subspaces of dim `ℓ` inside `H` (unless `ℓ = 0`).
    rcases Nat.eq_zero_or_pos ℓ with rfl | hnpos
    · have hq0 : q = 0 := by omega
      subst hq0
      simp only [Nat.sub_self, qBinom_zero, mul_one, Int.ofNat_zero, sub_self, zpow_zero]
      exact_mod_cast (Finset.card_le_one.2 fun a _ b _ => Subtype.ext
        ((Submodule.finrank_eq_zero.1 a.2).trans (Submodule.finrank_eq_zero.1 b.2).symm))
    · have hempty :
          (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) H ℓ =>
            Q.comap H.subtype ≤ L.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro L _ _
        have := Submodule.finrank_le L.1
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hpos : (0 : ℝ) ≤ qBinom 2 (ℓ - q) (ℓ - q) := by
        rw [qBinom_self (by norm_num)]; norm_num
      positivity
  · have hnum := card_zoomSet_eq_qBinom (Q.comap H.subtype) hQ'_rk hqℓ (by rw [hH]; omega)
    rw [ZMod.card, hH] at hnum
    rw [hnum]
    -- Ratio `qBinom 2 (n - 1 - q) (ℓ - q) / qBinom 2 (n - q) (ℓ - q) = (2^(n-ℓ) - 1)/(2^(n-q) - 1)
    -- ≤ 2^(q - ℓ)`.
    simp only [qBinom_eq_prod, Nat.cast_ofNat, Finset.prod_div_distrib]
    have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.range (ℓ - q), ((2 : ℝ) ^ (ℓ - q) - (2 : ℝ) ^ i) := by
      refine Finset.prod_pos fun i hi => ?_
      have : (2 : ℝ) ^ i < (2 : ℝ) ^ (ℓ - q) :=
        pow_lt_pow_right₀ (by norm_num) (Finset.mem_range.1 hi)
      linarith
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hden_pos]
    -- Compare numerators: `∏_{i < ℓ-q} (2^(n-1-q) - 2^i) ≤ 2^(q - ℓ) * ∏_{i < ℓ-q} (2^(n-q) - 2^i)`
    have hshift :
        ∏ i ∈ Finset.range (ℓ - q), ((2 : ℝ) ^ (n - 1 - q) - (2 : ℝ) ^ i) =
          (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) *
            ∏ i ∈ Finset.range (ℓ - q), ((2 : ℝ) ^ (n - q) - (2 : ℝ) ^ (i + 1)) := by
      have hmul :
          ∏ i ∈ Finset.range (ℓ - q), ((2 : ℝ) ^ (n - q) - (2 : ℝ) ^ (i + 1)) =
            (2 : ℝ) ^ (ℓ - q) *
              ∏ i ∈ Finset.range (ℓ - q), ((2 : ℝ) ^ (n - 1 - q) - (2 : ℝ) ^ i) := by
        calc _ = ∏ i ∈ Finset.range (ℓ - q),
                  ((2 : ℝ) * ((2 : ℝ) ^ (n - 1 - q) - (2 : ℝ) ^ i)) := by
                    refine Finset.prod_congr rfl fun i _ => ?_
                    have h1 : n - q = (n - 1 - q) + 1 := by omega
                    conv_lhs => rw [h1, pow_succ', pow_succ']
                    ring
          _ = (2 : ℝ) ^ (ℓ - q) *
                ∏ i ∈ Finset.range (ℓ - q), ((2 : ℝ) ^ (n - 1 - q) - (2 : ℝ) ^ i) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hmul, ← mul_assoc, ← zpow_natCast (2 : ℝ) (ℓ - q), ← zpow_add₀ (by norm_num)]
      have h0 : ((q : ℤ) - (ℓ : ℤ)) + ((ℓ - q : ℕ) : ℤ) = 0 := by omega
      rw [h0, zpow_zero, one_mul]
    rw [hshift]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun i hi => ?_) (fun i _ => ?_)
    · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (n - q) :=
        pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.1 hi; omega)
      linarith
    · have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
      linarith

/-- The vertex set `S'` of the Section 2.2.1 subspace example: `ℓ`-subspaces `L` with
`dim(L ∩ Z) = 2` on which the three functionals `⟨z, ·⟩|_L` (`z ∈ (L ∩ Z) \ {0}`) are distinct. -/
noncomputable def subspaceExampleSet {n ℓ : ℕ} (Z : Submodule (ZMod 2) (F2Vec n)) :
    Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun L =>
    Module.finrank (ZMod 2) ↥(L.1 ⊓ Z) = 2 ∧
      ∀ z : F2Vec n, z ∈ L.1 ⊓ Z → z ≠ 0 → (f2InnerProd z).domRestrict L.1 ≠ 0

/-- The Section 2.2.1 subspace example assignment `F[L] = {⟨z, ·⟩|_L | z ∈ (L ∩ Z) \ {0}}`. -/
noncomputable def subspaceExampleAssignment {n ℓ : ℕ} (Z : Submodule (ZMod 2) (F2Vec n))
    (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : Finset (L.1 →ₗ[ZMod 2] ZMod 2) :=
  @Finset.image (F2Vec n) (L.1 →ₗ[ZMod 2] ZMod 2) (fun _ _ => Classical.propDecidable _)
    (fun z => (f2InnerProd z).domRestrict L.1)
    (@Finset.filter (F2Vec n) (fun z => z ∈ L.1 ⊓ Z ∧ z ≠ 0)
      (fun _ => @instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) Finset.univ)

/-- Membership characterization for `subspaceExampleAssignment`. -/
theorem mem_subspaceExampleAssignment {n ℓ : ℕ} (Z : Submodule (ZMod 2) (F2Vec n))
    (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (φ : L.1 →ₗ[ZMod 2] ZMod 2) :
    φ ∈ subspaceExampleAssignment Z L ↔
      ∃ z : F2Vec n, z ∈ L.1 ⊓ Z ∧ z ≠ 0 ∧ (f2InnerProd z).domRestrict L.1 = φ := by
  simp only [subspaceExampleAssignment, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

/-- On every `L ∈ subspaceExampleSet Z`, the list `subspaceExampleAssignment Z L` has exact
size `3`. -/
theorem card_subspaceExampleAssignment {n ℓ : ℕ} (Z : Submodule (ZMod 2) (F2Vec n))
    {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ} (hL : L ∈ subspaceExampleSet Z) :
    (subspaceExampleAssignment Z L).card = 3 := by
  classical
  simp only [subspaceExampleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hL
  unfold subspaceExampleAssignment
  rw [@Finset.card_image_of_injOn _ _ _ _ (fun _ _ => Classical.propDecidable _)]
  · have hcard : (Finset.univ.filter fun z : F2Vec n => z ∈ L.1 ⊓ Z).card = 4 := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hL.1]
      norm_num
    have h0 : (0 : F2Vec n) ∈ Finset.univ.filter fun z : F2Vec n => z ∈ L.1 ⊓ Z := by simp
    refine (congrArg Finset.card (Finset.ext fun z => ?_)).trans
      (by rw [Finset.card_erase_of_mem h0, hcard])
    simp [and_comm]
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    by_contra hne
    have hsub_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.2 hne
    have hsub_mem : z₁ - z₂ ∈ L.1 ⊓ Z := Submodule.sub_mem _ hz₁.1 hz₂.1
    apply hL.2 (z₁ - z₂) hsub_mem hsub_ne
    ext ⟨x, hx⟩
    have h1 := congrArg (fun φ => φ ⟨x, hx⟩) heq
    simp only [LinearMap.domRestrict_apply, f2InnerProd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply] at h1 ⊢
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, sub_self]

/-- **Section 2.2.1 (edge consistency)**: `subspaceExampleAssignment Z` is edge-consistent on
`subspaceExampleSet Z`. -/
theorem subspaceExample_edgeConsistent {n ℓ : ℕ} (Z : Submodule (ZMod 2) (F2Vec n))
    {L₁ L₂ : GrassmannVertex (ZMod 2) (F2Vec n) ℓ}
    (hL₁ : L₁ ∈ subspaceExampleSet Z) (_hL₂ : L₂ ∈ subspaceExampleSet Z)
    (hadj : (grassmannGraph (ZMod 2) (F2Vec n) ℓ).Adj L₁ L₂) :
    ∃ a₁ ∈ subspaceExampleAssignment Z L₁, ∃ a₂ ∈ subspaceExampleAssignment Z L₂,
      ∀ x : F2Vec n, (hx₁ : x ∈ L₁.1) → (hx₂ : x ∈ L₂.1) →
        a₁ ⟨x, hx₁⟩ = a₂ ⟨x, hx₂⟩ := by
  classical
  simp only [subspaceExampleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hL₁
  -- `dim(L₁ ⊓ L₂ ⊓ Z) ≥ dim(L₁ ⊓ Z) + dim(L₁ ⊓ L₂) - dim(L₁) = 2 + (ℓ - 1) - ℓ = 1`.
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (L₁.1 ⊓ Z) (L₁.1 ⊓ L₂.1)
  have hsup_le : (L₁.1 ⊓ Z) ⊔ (L₁.1 ⊓ L₂.1) ≤ L₁.1 := sup_le inf_le_left inf_le_left
  have hsup_rk : Module.finrank (ZMod 2) ↥((L₁.1 ⊓ Z) ⊔ (L₁.1 ⊓ L₂.1)) ≤ ℓ :=
    (Submodule.finrank_mono hsup_le).trans_eq L₁.2
  have hinf_eq : (L₁.1 ⊓ Z) ⊓ (L₁.1 ⊓ L₂.1) = (L₁.1 ⊓ L₂.1) ⊓ Z := by
    ac_rfl
  rw [hL₁.1, hinf_eq] at hmod
  rw [grassmannGraph_adj] at hadj
  have hrk_pos : 0 < Module.finrank (ZMod 2) ↥((L₁.1 ⊓ L₂.1) ⊓ Z) := by omega
  obtain ⟨z, hz, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (L₁.1 ⊓ L₂.1) ⊓ Z)
    (fun hbot => by rw [hbot, finrank_bot] at hrk_pos; omega)
  refine ⟨(f2InnerProd z).domRestrict L₁.1, ?_, (f2InnerProd z).domRestrict L₂.1, ?_, ?_⟩
  · exact (mem_subspaceExampleAssignment Z L₁ _).2 ⟨z, ⟨hz.1.1, hz.2⟩, hz_ne, rfl⟩
  · exact (mem_subspaceExampleAssignment Z L₂ _).2 ⟨z, ⟨hz.1.2, hz.2⟩, hz_ne, rfl⟩
  · intro x hx₁ hx₂; rfl

/-- **Section 2.2.1 (global agreement upper bound)**: for any subspace `Z ≤ 𝔽₂ⁿ` of dimension
`n - ℓ` (`2 * ℓ ≤ n`), every global linear functional `g : 𝔽₂ⁿ →ₗ 𝔽₂` agrees with
`subspaceExampleAssignment Z` on at most a `3 * 2 ^ (-ℓ : ℤ)` fraction of `ℓ`-subspaces. -/
theorem subspaceExample_global_agreement_le {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n)
    (Z : Submodule (ZMod 2) (F2Vec n)) (hZ : Module.finrank (ZMod 2) Z = n - ℓ)
    (g : F2Vec n →ₗ[ZMod 2] ZMod 2) :
    zoomAgreement (ℓ := ℓ) (⊥ : Submodule (ZMod 2) (F2Vec n))
      (subspaceExampleSet (ℓ := ℓ) Z) (subspaceExampleAssignment (ℓ := ℓ) Z) g ≤
      3 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  classical
  obtain ⟨w, rfl, -⟩ := exists_unique_f2InnerProd g
  have hcard_tot_pos : (0 : ℝ) < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) := by
    exact_mod_cast card_grassmannVertex_pos (F := ZMod 2) (V := F2Vec n)
      (by rw [Module.finrank_fin_fun]; omega)
  -- Rewrite `zoomAgreement ⊥` as `card / card_tot`.
  have hbot_univ :
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        (⊥ : Submodule (ZMod 2) (F2Vec n)) ≤ L.1) = Finset.univ := by
    ext L; simp
  have hagree_eq :
      zoomAgreement (ℓ := ℓ) (⊥ : Submodule (ZMod 2) (F2Vec n))
        (subspaceExampleSet (ℓ := ℓ) Z) (subspaceExampleAssignment (ℓ := ℓ) Z) (f2InnerProd w) =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          L ∈ subspaceExampleSet Z ∧
            (f2InnerProd w).domRestrict L.1 ∈ subspaceExampleAssignment Z L).card : ℝ) /
        (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
    rw [zoomAgreement_eq_card_div]
    have hnum :
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          (⊥ : Submodule (ZMod 2) (F2Vec n)) ≤ L.1 ∧ L ∈ subspaceExampleSet Z ∧
            (f2InnerProd w).domRestrict L.1 ∈ subspaceExampleAssignment Z L) =
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          L ∈ subspaceExampleSet Z ∧
            (f2InnerProd w).domRestrict L.1 ∈ subspaceExampleAssignment Z L) := by
      ext L; simp
    rw [hnum, hbot_univ, Finset.card_univ]
  rw [hagree_eq, div_le_iff₀ hcard_tot_pos]
  -- If `f2InnerProd w|_L ∈ F[L]`, then `∃ z ∈ Z \ {0}` with `z ∈ L` and `L ≤ ker(f2InnerProd(w -
  -- z))`.
  let Znz : Finset (F2Vec n) := Finset.univ.filter fun z => z ∈ Z ∧ z ≠ 0
  let hit (z : F2Vec n) : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :=
    Finset.univ.filter fun L => z ∈ L.1 ∧ L.1 ≤ LinearMap.ker (f2InnerProd (w - z))
  have hsub :
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        L ∈ subspaceExampleSet Z ∧
          (f2InnerProd w).domRestrict L.1 ∈ subspaceExampleAssignment Z L) ⊆
      Znz.biUnion hit := by
    intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, subspaceExampleAssignment,
      Finset.mem_image] at hL
    obtain ⟨_, z, hz, heq⟩ := hL
    refine Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.1.2, hz.2⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.1.1, fun x hx => ?_⟩⟩
    rw [LinearMap.mem_ker]
    have h1 := congrArg (fun φ => φ ⟨x, hx⟩) heq
    simp only [LinearMap.domRestrict_apply, f2InnerProd, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  -- For any nonzero `z ∈ 𝔽₂ⁿ`, `card {L | z ∈ L} = ((2^ℓ - 1) / (2^n - 1)) * card_tot`.
  have hcontain (z : F2Vec n) (hz : z ≠ 0) :
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => z ∈ L.1).card : ℝ) =
        (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
          (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
    set Q := Submodule.span (ZMod 2) ({z} : Set (F2Vec n))
    have hQrk : Module.finrank (ZMod 2) Q = 1 := finrank_span_singleton hz
    have hfilt :
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => z ∈ L.1) =
          Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1 := by
      ext L; simp [Q, Submodule.span_singleton_le_iff_mem]
    rw [hfilt]
    have hn_rk : Module.finrank (ZMod 2) (F2Vec n) = n := by
      rw [Module.finrank_fin_fun]
    have h1 := card_zoomSet_eq_qBinom Q hQrk h1 (by rw [hn_rk]; omega)
    have h2 := card_grassmannVertex (F := ZMod 2) (V := F2Vec n) (ℓ := ℓ) (by rw [hn_rk]; omega)
    rw [ZMod.card, hn_rk] at h1 h2
    rw [h1, h2, qBinom_eq_prod, qBinom_eq_prod]
    have hratio :
        (∏ i ∈ Finset.range (ℓ - 1), (((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ i) / ((2 : ℝ) ^ (ℓ - 1) -
          (2 : ℝ) ^ i))) =
          (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
            ∏ i ∈ Finset.range ℓ, (((2 : ℝ) ^ n - (2 : ℝ) ^ i) / ((2 : ℝ) ^ ℓ - (2 : ℝ) ^ i)) := by
      cases hℓ' : ℓ with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel, Finset.prod_range_succ']
        have hstep :
            ∏ i ∈ Finset.range m, (((2 : ℝ) ^ n - (2 : ℝ) ^ (i + 1)) / ((2 : ℝ) ^ (m +
              1) - (2 : ℝ) ^ (i + 1))) =
              ∏ i ∈ Finset.range m, (((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ i) / ((2 : ℝ) ^ m -
                (2 : ℝ) ^ i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1, pow_succ', pow_succ', pow_succ']
          have h2ne : (2 : ℝ) ≠ 0 := by norm_num
          field_simp [h2ne]
        rw [hstep]
        have h1ne : (2 : ℝ) ^ n - 1 ≠ 0 := by
          have : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
          linarith
        have h2ne : (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := by
          have : (1 : ℝ) < (2 : ℝ) ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
          linarith
        field_simp [h1ne, h2ne]
    exact hratio
  -- Bound each `hit z`: if `z = w`, `≤ ((2^ℓ - 1)/(2^n - 1)) * N ≤ 2^{-ℓ} * N`;
  -- if `z ≠ w`, `≤ 2^{1 - ℓ} * ((2^ℓ - 1)/(2^n - 1)) * N`.
  have hhit_ne (z : F2Vec n) (hz : z ≠ 0) (hzw : z ≠ w) :
      ((hit z).card : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
          (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
    set Q := Submodule.span (ZMod 2) ({z} : Set (F2Vec n))
    have hQrk : Module.finrank (ZMod 2) Q = 1 := finrank_span_singleton hz
    have hHrk : Module.finrank (ZMod 2) (LinearMap.ker (f2InnerProd (w - z))) = n - 1 :=
      finrank_ker_f2InnerProd (sub_ne_zero.2 hzw.symm)
    by_cases hQH : Q ≤ LinearMap.ker (f2InnerProd (w - z))
    · have hfilt : hit z = Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q ≤ L.1 ∧ L.1 ≤ LinearMap.ker (f2InnerProd (w - z)) := by
        ext L; simp [hit, Q, Submodule.span_singleton_le_iff_mem]
      rw [hfilt]
      have hle := card_zoom_in_hyperplane_le hQrk hHrk hQH h1 (by omega)
      have hqcard :
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1).card : ℝ) =
            (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
              (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
        have hf : (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1) =
            Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => z ∈ L.1 := by
          ext L; simp [Q, Submodule.span_singleton_le_iff_mem]
        rw [hf, hcontain z hz]
      rw [hqcard] at hle
      linarith
    · have hempty : hit z = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro L _ ⟨hzL, hLH⟩
        exact hQH ((Submodule.span_singleton_le_iff_mem z _).2 (hLH hzL))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have h1_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
        linarith
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
        have : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
        linarith
      positivity
  -- Sum over `z ∈ Znz`: separate `z = w` (at most 1 term) and `z ≠ w` (at most `2^{n - ℓ} - 1`
  -- terms).
  have hZnz_card : Znz.card = 2 ^ (n - ℓ) - 1 := by
    have hZcard : (Finset.univ.filter fun z : F2Vec n => z ∈ Z).card = 2 ^ (n - ℓ) := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hZ]
    have h0 : (0 : F2Vec n) ∈ Finset.univ.filter fun z : F2Vec n => z ∈ Z := by simp
    have hf : Znz = (Finset.univ.filter fun z : F2Vec n => z ∈ Z).erase 0 := by
      ext z; simp [Znz, and_comm]
    rw [hf, Finset.card_erase_of_mem h0, hZcard]
  have hratio_le : ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    rw [div_le_iff₀ hden_pos, zpow_neg, zpow_natCast]
    have h2 : (2 : ℝ) ^ (2 * ℓ) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) h2ℓ
    have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (2 * ℓ) := by rw [← pow_add, two_mul]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ h2p]
    nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ ℓ from one_le_pow₀ (by norm_num)]
  have hZprod_le : (Znz.card : ℝ) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) ≤ 1 := by
    rw [hZnz_card]
    have hsub : ((2 ^ (n - ℓ) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n - ℓ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; simp
    rw [hsub]
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    rw [mul_div_assoc', div_le_one hden_pos]
    have hmul : (2 : ℝ) ^ (n - ℓ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h1a : (1 : ℝ) ≤ (2 : ℝ) ^ (n - ℓ) := one_le_pow₀ (by norm_num)
    have h1b : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    nlinarith
  calc ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          L ∈ subspaceExampleSet Z ∧
            (f2InnerProd w).domRestrict L.1 ∈ subspaceExampleAssignment Z L).card : ℝ)
      ≤ ((Znz.biUnion hit).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ z ∈ Znz, ((hit z).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ z ∈ Znz,
          ((if z = w then (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) else 0) +
            (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1))) *
            (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hznz : z ≠ 0 := (Finset.mem_filter.1 hz).2.2
          by_cases hzw : z = w
          · rw [ite_eq_left hzw]
            have hle_c : (hit z).card ≤
                (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => z ∈ L.1).card :=
              Finset.card_le_card fun L hL =>
                Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hL).2.1⟩
            have hle_r : ((hit z).card : ℝ) ≤
                (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
                  (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
              rw [← hcontain z hznz]; exact_mod_cast hle_c
            have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) *
                (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
                  (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
              have : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
              positivity
            linarith
          · rw [ite_eq_right hzw, zero_add]
            exact hhit_ne z hznz hzw
    _ = ((∑ z ∈ Znz, if z = w then (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) else 0) +
          (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) *
            ((Znz.card : ℝ) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)))) *
          (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ ((2 : ℝ) ^ (-(ℓ : ℤ)) + (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) * 1) *
          (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hcard_tot_pos.le
          have h1 : ∑ z ∈ Znz, (if z = w then (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) else 0) ≤
              (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact hratio_le
            · positivity
          have h2 : (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) *
              ((Znz.card : ℝ) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1))) ≤
              (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left hZprod_le (by positivity)
          linarith
    _ = 3 * (2 : ℝ) ^ (-(ℓ : ℤ)) * (Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n) ℓ) : ℝ) := by
          have hpow : (2 : ℝ) ^ ((1 : ℤ) - (ℓ : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one]
          rw [hpow]; ring

/-- **Section 2.2.2 (zoom-in recovery on the subspace example)**: zooming into `Q = span{z}`
for any nonzero `z ∈ Z` makes `f2InnerProd z` agree with `subspaceExampleAssignment Z` on
every `L ∈ Zoom_Q ∩ subspaceExampleSet Z`. -/
theorem subspaceExample_zoom_agreement_eq {n ℓ : ℕ} (Z : Submodule (ZMod 2) (F2Vec n))
    {z : F2Vec n} (hzZ : z ∈ Z) (hz0 : z ≠ 0)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Submodule.span (ZMod 2) ({z} : Set (F2Vec n)) ≤ L.1 ∧ L ∈ subspaceExampleSet Z]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Submodule.span (ZMod 2) ({z} : Set (F2Vec n)) ≤ L.1] :
    zoomAgreement (ℓ := ℓ) (Submodule.span (ZMod 2) ({z} : Set (F2Vec n)))
      (subspaceExampleSet (ℓ := ℓ) Z) (subspaceExampleAssignment (ℓ := ℓ) Z) (f2InnerProd z) =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Submodule.span (ZMod 2) ({z} : Set (F2Vec n)) ≤ L.1 ∧
            L ∈ subspaceExampleSet Z).card : ℝ) /
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Submodule.span (ZMod 2) ({z} : Set (F2Vec n)) ≤ L.1).card : ℝ) := by
  classical
  rw [zoomAgreement_eq_card_div]
  have hfilt :
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Submodule.span (ZMod 2) ({z} : Set (F2Vec n)) ≤ L.1 ∧ L ∈ subspaceExampleSet Z ∧
          (f2InnerProd z).domRestrict L.1 ∈ subspaceExampleAssignment Z L) =
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Submodule.span (ZMod 2) ({z} : Set (F2Vec n)) ≤ L.1 ∧ L ∈ subspaceExampleSet Z) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.span_singleton_le_iff_mem]
    refine ⟨fun ⟨hzL, hS, _⟩ => ⟨hzL, hS⟩, fun ⟨hzL, hS⟩ => ⟨hzL, hS, ?_⟩⟩
    exact (mem_subspaceExampleAssignment Z L _).2 ⟨z, ⟨hzL, hzZ⟩, hz0, rfl⟩
  rw [hfilt]

/-! ### Theorem 2.6 (Section C.2): Blinovsky list-decoding upper bound -/

/-- Two distinct global linear functionals `g₁ ≠ g₂ : 𝔽₂ⁿ →ₗ 𝔽₂` agree on at most a `2 ^ (q - ℓ)`
fraction of `ℓ`-subspaces containing a `q`-subspace `Q`. -/
theorem card_zoom_agree_two_le {n ℓ q : ℕ} {Q : Submodule (ZMod 2) (F2Vec n)}
    (hq : Module.finrank (ZMod 2) Q = q) (hqℓ : q ≤ ℓ) (hℓn : ℓ ≤ n)
    {g₁ g₂ : F2Vec n →ₗ[ZMod 2] ZMod 2} (hne : g₁ ≠ g₂)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1 ∧ g₁.domRestrict L.1 = g₂.domRestrict L.1]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1] :
    ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q ≤ L.1 ∧ g₁.domRestrict L.1 = g₂.domRestrict L.1).card : ℝ) ≤
      (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) *
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q ≤ L.1).card : ℝ) := by
  classical
  obtain ⟨u, hu, -⟩ := exists_unique_f2InnerProd (g₁ - g₂)
  have hu0 : u ≠ 0 := by
    intro h0
    apply hne
    have : g₁ - g₂ = 0 := by
      rw [hu, h0]; ext x; simp [f2InnerProd]
    exact sub_eq_zero.1 this
  set H := LinearMap.ker (f2InnerProd u)
  have hHrk : Module.finrank (ZMod 2) H = n - 1 := finrank_ker_f2InnerProd hu0
  have heq_iff (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
      g₁.domRestrict L.1 = g₂.domRestrict L.1 ↔ L.1 ≤ H := by
    constructor
    · intro heq x hx
      rw [LinearMap.mem_ker, ← hu, LinearMap.sub_apply, sub_eq_zero]
      exact congrArg (fun φ => φ ⟨x, hx⟩) heq
    · intro hLH
      ext ⟨x, hx⟩
      have h0 : (g₁ - g₂) x = 0 := by rw [hu]; exact hLH hx
      exact sub_eq_zero.1 h0
  have hfilt :
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
        Q ≤ L.1 ∧ g₁.domRestrict L.1 = g₂.domRestrict L.1) =
      (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1 ∧ L.1 ≤ H) := by
    ext L; simp [heq_iff]
  rw [hfilt]
  by_cases hQH : Q ≤ H
  · exact card_zoom_in_hyperplane_le hq hHrk hQH hqℓ hℓn
  · have hempty :
        (Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q ≤ L.1 ∧ L.1 ≤ H) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro L _ ⟨hQL, hLH⟩
      exact hQH (le_trans hQL hLH)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Theorem 2.6** (Blinovsky list-decoding bound, Section C.2): if `F` assigns to each
`L ∈ S` a list of at most `j` linear functionals on `L`, `Q` is a `q`-subspace with `q ≤ ℓ ≤ n`,
and `j * 2 ^ (q - ℓ) < C ^ 2`, then at most `j * C / (C ^ 2 - j * 2 ^ (q - ℓ))` global linear
functionals `g : 𝔽₂ⁿ →ₗ 𝔽₂` have `zoomAgreement Q S F g ≥ C`. -/
theorem card_zoomAgreement_ge_le {n ℓ q j : ℕ} (hj : 1 ≤ j)
    [Fintype (F2Vec n →ₗ[ZMod 2] ZMod 2)]
    {Q : Submodule (ZMod 2) (F2Vec n)} (hq : Module.finrank (ZMod 2) Q = q)
    (hqℓ : q ≤ ℓ) (hℓn : ℓ ≤ n)
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Finset (L.1 →ₗ[ZMod 2] ZMod 2))
    (hF : ∀ L ∈ S, (F L).card ≤ j)
    {C : ℝ} (hC : 0 < C)
    (hden : (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) < C ^ 2)
    [DecidablePred fun g : F2Vec n →ₗ[ZMod 2] ZMod 2 => C ≤ zoomAgreement Q S F g] :
    ((Finset.univ.filter fun g : F2Vec n →ₗ[ZMod 2] ZMod 2 => C ≤ zoomAgreement Q S F g).card : ℝ) ≤
      (j : ℝ) * C / (C ^ 2 - (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ))) := by
  classical
  set G := Finset.univ.filter fun g : F2Vec n →ₗ[ZMod 2] ZMod 2 => C ≤ zoomAgreement Q S F g
  set m : ℝ := (G.card : ℝ)
  set ℒ := Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1
  set N : ℝ := (ℒ.card : ℝ)
  have hN_pos : 0 < N := by
    have h1 := card_zoomSet Q hq hqℓ
    have h2 : 0 < Fintype.card (GrassmannVertex (ZMod 2) (F2Vec n ⧸ Q) (ℓ - q)) := by
      refine card_grassmannVertex_pos ?_
      have := Submodule.finrank_quotient_add_finrank Q
      rw [Module.finrank_fin_fun, hq] at this
      omega
    have : 0 < ℒ.card := h1.symm ▸ h2
    dsimp only [N]
    exact_mod_cast this
  have hden_pos : 0 < C ^ 2 - (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) := sub_pos.2 hden
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  -- If `m ≤ j / C`, the bound holds immediately since `j / C ≤ j C / (C^2 - j 2^{q-ℓ})`.
  by_cases hm_small : m ≤ (j : ℝ) / C
  · refine hm_small.trans ?_
    rw [div_le_div_iff₀ hC hden_pos]
    have : 0 ≤ (j : ℝ) * (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) := by positivity
    nlinarith
  · push Not at hm_small
    -- Define the right-hand vertex set `R = {(L, σ) | L ∈ ℒ ∩ S, σ ∈ F L}` of size `≤ j N`.
    -- Count ordered pairs of distinct `g₁, g₂ ∈ G` sharing a right vertex `(L, σ)`.
    let deg (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (σ : L.1 →ₗ[ZMod 2] ZMod 2) : ℝ :=
      ((G.filter fun g => g.domRestrict L.1 = σ).card : ℝ)
    -- Total edges `E = ∑_{L ∈ ℒ ∩ S} ∑_{σ ∈ F L} deg L σ ≥ C * m * N`.
    let E : ℝ := ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, deg L σ
    have hE_ge : C * m * N ≤ E := by
      -- Swap sum: for each `g ∈ G`, inner count is `|{L ∈ ℒ ∩ S | g|_L ∈ F L}| ≥ C N`.
      have hswap : E = ∑ g ∈ G,
          ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L).card : ℝ) := by
        dsimp only [E, deg]
        calc ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, ((G.filter fun g => g.domRestrict L.1 = σ).card : ℝ)
            = ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, ∑ g ∈ G,
                if g.domRestrict L.1 = σ then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun σ _ => ?_
                  rw [Finset.sum_boole]
          _ = ∑ L ∈ ℒ.filter (· ∈ S), ∑ g ∈ G, ∑ σ ∈ F L,
                if g.domRestrict L.1 = σ then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun L _ => Finset.sum_comm
          _ = ∑ g ∈ G, ∑ L ∈ ℒ.filter (· ∈ S),
                if g.domRestrict L.1 ∈ F L then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun L _ => ?_
                  rw [Finset.sum_ite_eq]
          _ = ∑ g ∈ G,
                ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
                  Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L).card : ℝ) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  congr 2
                  ext L
                  simp [ℒ, and_assoc]
      rw [hswap]
      calc C * m * N = ∑ _g ∈ G, C * N := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ g ∈ G,
              ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
                Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L).card : ℝ) := by
              refine Finset.sum_le_sum fun g hg => ?_
              have hg' : C ≤ zoomAgreement Q S F g := (Finset.mem_filter.1 hg).2
              rw [zoomAgreement_eq_card_div] at hg'
              rwa [le_div_iff₀ hN_pos] at hg'
    -- Count ordered colliding triples `T = ∑_{L ∈ ℒ ∩ S} ∑_{σ ∈ F L} deg(L, σ) * (deg(L, σ) - 1)`.
    let T : ℝ := ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, deg L σ * (deg L σ - 1)
    -- Lower bound via Cauchy–Schwarz: `∑ deg^2 ≥ E^2 / |R| ≥ E^2 / (j N)`.
    have hR_le : (∑ L ∈ ℒ.filter (· ∈ S), ((F L).card : ℝ)) ≤ (j : ℝ) * N := by
      calc ∑ L ∈ ℒ.filter (· ∈ S), ((F L).card : ℝ)
          ≤ ∑ _L ∈ ℒ.filter (· ∈ S), (j : ℝ) :=
              Finset.sum_le_sum fun L hL => by exact_mod_cast hF L (Finset.mem_filter.1 hL).2
        _ = ((ℒ.filter (· ∈ S)).card : ℝ) * (j : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * (j : ℝ) :=
              mul_le_mul_of_nonneg_right
                (by dsimp only [N]; exact_mod_cast Finset.card_filter_le _ _) hj_pos.le
        _ = (j : ℝ) * N := mul_comm _ _
    have hCS : E ^ 2 ≤ (j : ℝ) * N * ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, deg L σ ^ 2 := by
      -- Flatten double sum over `Σ L ∈ ℒ ∩ S, F L` via `Finset.sigma` and apply Cauchy-Schwarz.
      let R := (ℒ.filter (· ∈ S)).sigma F
      have hE_eq : E = ∑ p ∈ R, (1 : ℝ) * deg p.1 p.2 := by
        rw [Finset.sum_sigma]; simp [E]
      have hsq_eq :
          (∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, deg L σ ^ 2) = ∑ p ∈ R, deg p.1 p.2 ^ 2 := by
        rw [Finset.sum_sigma]
      have hR_card : (R.card : ℝ) ≤ (j : ℝ) * N := by
        rw [Finset.card_sigma, Nat.cast_sum]
        exact hR_le
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun p => deg p.1 p.2)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      rw [hE_eq, hsq_eq]
      exact h1.trans (mul_le_mul_of_nonneg_right hR_card
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hT_lower : C ^ 2 * m ^ 2 * N / (j : ℝ) - C * m * N ≤ T := by
      have hT_eq : T = (∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, deg L σ ^ 2) - E := by
        dsimp only [T, E]
        simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
      have hsq_ge : E ^ 2 / ((j : ℝ) * N) ≤ ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, deg L σ ^ 2 := by
        rw [div_le_iff₀ (mul_pos hj_pos hN_pos)]
        linarith
      -- Since `E ≥ C m N > j N`, the quadratic `t ↦ t^2 / (j N) - t` is increasing on `[j N, ∞)`.
      have hCmN_gt : (j : ℝ) * N < C * m * N := by
        have h1 : (j : ℝ) < C * m := by
          have := (div_lt_iff₀ hC).1 hm_small
          linarith
        nlinarith
      have hquad_mono :
          (C * m * N) ^ 2 / ((j : ℝ) * N) - C * m * N ≤ E ^ 2 / ((j : ℝ) * N) - E := by
        have hdiff :
            (E ^ 2 / ((j : ℝ) * N) - E) - ((C * m * N) ^ 2 / ((j : ℝ) * N) - C * m * N) =
              (E - C * m * N) * ((E + C * m * N) / ((j : ℝ) * N) - 1) := by
          field_simp [hj_pos.ne', hN_pos.ne']; ring
        have hfac1 : 0 ≤ E - C * m * N := sub_nonneg.2 hE_ge
        have hfac2 : 0 ≤ (E + C * m * N) / ((j : ℝ) * N) - 1 := by
          have hjN_pos : 0 < (j : ℝ) * N := mul_pos hj_pos hN_pos
          rw [sub_nonneg, le_div_iff₀ hjN_pos]
          linarith
        linarith [mul_nonneg hfac1 hfac2]
      have hsimp : (C * m * N) ^ 2 / ((j : ℝ) * N) = C ^ 2 * m ^ 2 * N / (j : ℝ) := by
        field_simp [hj_pos.ne', hN_pos.ne']
      rw [hsimp] at hquad_mono
      linarith
    -- Upper bound on `T`: each distinct `(g₁, g₂)` agrees on at most `2^(q-ℓ) N` spaces `L`.
    have hT_upper : T ≤ m ^ 2 * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) * N := by
      have hT_swap :
          T = ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
            ((ℒ.filter fun L => L ∈ S ∧ g₁.domRestrict L.1 ∈ F L ∧
              g₁.domRestrict L.1 = g₂.domRestrict L.1).card : ℝ) := by
        -- For each `(L, σ)`, `deg * (deg - 1)` counts ordered distinct `(g₁, g₂)` with `gᵢ|_L = σ`.
        have hpt (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (σ : L.1 →ₗ[ZMod 2] ZMod 2) :
            deg L σ * (deg L σ - 1) =
              ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
                if g₁.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ then (1 : ℝ) else 0 := by
          set A := G.filter fun g => g.domRestrict L.1 = σ
          have hrhs :
              (∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
                if g₁.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ then (1 : ℝ) else 0) =
              ∑ g₁ ∈ A, ∑ g₂ ∈ A.erase g₁, (1 : ℝ) := by
            calc _ = ∑ g₁ ∈ G, if g₁.domRestrict L.1 = σ then
                      ∑ g₂ ∈ G.erase g₁, if g₂.domRestrict L.1 = σ then (1 : ℝ) else 0
                    else 0 := by
                      refine Finset.sum_congr rfl fun g₁ _ => ?_
                      by_cases h1 : g₁.domRestrict L.1 = σ <;> simp [h1]
              _ = ∑ g₁ ∈ A, ∑ g₂ ∈ G.erase g₁, if g₂.domRestrict L.1 = σ then (1 : ℝ) else 0 := by
                    rw [← Finset.sum_filter]
              _ = ∑ g₁ ∈ A, ∑ g₂ ∈ A.erase g₁, (1 : ℝ) := by
                    refine Finset.sum_congr rfl fun g₁ _ => ?_
                    rw [← Finset.sum_filter]
                    congr 1
                    ext g₂; simp [A, and_assoc]
          rw [hrhs]
          have hcard : ∀ g₁ ∈ A, (∑ _g₂ ∈ A.erase g₁, (1 : ℝ)) = (A.card : ℝ) - 1 := by
            intro g₁ hg₁
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hg₁]
            have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨g₁, hg₁⟩
            rw [Nat.cast_sub hpos, Nat.cast_one]
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul]
        dsimp only [T]
        simp_rw [hpt]
        -- Swap `∑_{L ∈ ℒ ∩ S} ∑_{σ ∈ F L}` inside `∑_{g₁ ∈ G} ∑_{g₂ ∈ G.erase g₁}`
        calc ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L, ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
                (if g₁.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ then (1 : ℝ) else 0)
            = ∑ L ∈ ℒ.filter (· ∈ S), ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, ∑ σ ∈ F L,
                (if g₁.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun L _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
          _ = ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, ∑ L ∈ ℒ.filter (· ∈ S), ∑ σ ∈ F L,
                (if g₁.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ then (1 : ℝ) else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
          _ = ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
                ((ℒ.filter fun L => L ∈ S ∧ g₁.domRestrict L.1 ∈ F L ∧
                  g₁.domRestrict L.1 = g₂.domRestrict L.1).card : ℝ) := by
                  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
                  have hinner (L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) :
                      (∑ σ ∈ F L, if g₁.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ
                        then (1 : ℝ) else 0) =
                      if g₁.domRestrict L.1 ∈ F L ∧ g₁.domRestrict L.1 = g₂.domRestrict L.1
                        then 1 else 0 := by
                    by_cases h12 : g₁.domRestrict L.1 = g₂.domRestrict L.1
                    · rw [h12]
                      have : (∑ σ ∈ F L, if g₂.domRestrict L.1 = σ ∧ g₂.domRestrict L.1 = σ
                          then (1 : ℝ) else 0) =
                          ∑ σ ∈ F L, if g₂.domRestrict L.1 = σ then (1 : ℝ) else 0 := by
                        refine Finset.sum_congr rfl fun σ _ => by simp
                      rw [this, Finset.sum_ite_eq]
                      simp
                    · rw [ite_eq_right (fun h => h12 h.2)]
                      refine Finset.sum_eq_zero fun σ _ =>
                        ite_eq_right fun ⟨h1, h2⟩ => h12 (h1.trans h2.symm)
                  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  congr 2
                  ext L; simp [and_assoc]
      rw [hT_swap]
      calc ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
              ((ℒ.filter fun L => L ∈ S ∧ g₁.domRestrict L.1 ∈ F L ∧
                g₁.domRestrict L.1 = g₂.domRestrict L.1).card : ℝ)
          ≤ ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) * N := by
              refine Finset.sum_le_sum fun g₁ _ => Finset.sum_le_sum fun g₂ hg₂ => ?_
              have hne : g₁ ≠ g₂ := (Finset.mem_erase.1 hg₂).1.symm
              have hsub :
                  (ℒ.filter fun L => L ∈ S ∧ g₁.domRestrict L.1 ∈ F L ∧
                    g₁.domRestrict L.1 = g₂.domRestrict L.1) ⊆
                  Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
                    Q ≤ L.1 ∧ g₁.domRestrict L.1 = g₂.domRestrict L.1 := by
                intro L hL
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℒ] at hL ⊢
                exact ⟨hL.1, hL.2.2.2⟩
              exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
                (card_zoom_agree_two_le hq hqℓ hℓn hne)
        _ ≤ ∑ _g₁ ∈ G, ∑ _g₂ ∈ G, (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) * N := by
              refine Finset.sum_le_sum fun g₁ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset g₁ G)
                  (fun _ _ _ => by positivity)
        _ = m ^ 2 * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) * N := by
              simp only [Finset.sum_const, nsmul_eq_mul, m]; ring
    -- Combine lower and upper bounds on `T` and solve for `m`.
    have hcomb : C ^ 2 * m ^ 2 * N / (j : ℝ) - C * m * N ≤
        m ^ 2 * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ)) * N := hT_lower.trans hT_upper
    have hm_pos : 0 < m := lt_trans (div_pos hj_pos hC) hm_small
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hcomb hj_pos.le
    have hsimp : (C ^ 2 * m ^ 2 * N / (j : ℝ) - C * m * N) * (j : ℝ) =
        C ^ 2 * m ^ 2 * N - (j : ℝ) * C * m * N := by
      field_simp [hj_pos.ne']
    rw [hsimp] at hmul
    have hdiv_mN : m * (C ^ 2 - (j : ℝ) * (2 : ℝ) ^ ((q : ℤ) - (ℓ : ℤ))) * (m * N) ≤
        ((j : ℝ) * C) * (m * N) := by nlinarith
    exact le_of_mul_le_mul_right hdiv_mN (mul_pos hm_pos hN_pos)


end Papers.toc_v021a010

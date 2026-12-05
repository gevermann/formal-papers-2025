
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana del Barco, Gustavo Infanti,
   Exequiel Rivas, Paul Schwahn, "Formalizing a classification theorem for low-dimensional
   solvable Lie algebras in Lean", arXiv:2505.19975, https://arxiv.org/abs/2505.19975. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19975.Classification12
public import Papers.arxiv_2505_19975.ModelInvariants3

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Basis Characterizations for 3-Dimensional Solvable Lie Algebras (`arXiv:2505.19975v1`, Sec. 4.1)

This module formalizes the basis characterization lemmas for 3-dimensional solvable Lie algebras
from Section 4.1 of del Barco, Infanti, Rivas, and Schwahn (`arXiv:2505.19975v1`):

* `Dim3.commutator_finrank_le_two`: if `L` is a 3-dimensional solvable Lie algebra over a field
  `K`, then `Module.finrank K (LieAlgebra.commutator K L) ≤ 2`.
* `Dim3.case1_center_le`: a 3-dimensional Lie algebra `L` has a 1-dimensional commutator ideal
  containing its center (`_root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L`) if and only if
  it admits a Heisenberg basis `B : Module.Basis (Fin 3) K L` satisfying
  `⁅B 1, B 2⁆ = B 0 ∧ ⁅B 0, B 1⁆ = 0 ∧ ⁅B 0, B 2⁆ = 0`.
* `Dim3.case1_not_center_le`: a 3-dimensional Lie algebra `L` has a 1-dimensional commutator ideal
  not containing its center (`¬ (_root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L)`) if and
  only if it admits an `𝔞𝔣𝔣(K) ⊕ K` basis `B : Module.Basis (Fin 3) K L` satisfying
  `⁅B 0, B 1⁆ = 0 ∧ ⁅B 0, B 2⁆ = 0 ∧ ⁅B 1, B 2⁆ = B 1`.
* `Dim3.case2`: a 3-dimensional Lie algebra `L` has a 2-dimensional commutator ideal if and only if
  it admits a basis corresponding to `Dim3.Hyperbolic K`, `Dim3.Family K α 0` (`α ≠ 0`), or
  `Dim3.Family K α 1` (`α ≠ 0`).
* Center dimensions for `Dim3.Abelian K`, `Dim3.Hyperbolic K`, and `Dim3.Family K α β`.
-/

@[expose] public section

namespace Papers.arxiv_2505_19975

namespace Dim3

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-! ### 1. Commutator Dimension Bound for 3-Dimensional Solvable Lie Algebras -/

/-- **For a 3-dimensional solvable Lie algebra `L`, the commutator ideal has dimension at most 2**
(`arXiv:2505.19975v1`, Section 4.1). If `Module.finrank K (LieAlgebra.commutator K L) = 3`, then
`[L, L] = L`, so every term of the derived series equals `⊤`, contradicting solvability. -/
theorem commutator_finrank_le_two (h : Module.finrank K L = 3)
    (hs : _root_.LieAlgebra.IsSolvable L) :
    Module.finrank K (LieAlgebra.commutator K L) ≤ 2 := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hle : Module.finrank K (LieAlgebra.commutator K L) ≤ 3 := by
    have hsub := Submodule.finrank_le (LieAlgebra.commutator K L).toSubmodule
    rwa [h] at hsub
  by_contra hgt
  have h3 : Module.finrank K (LieAlgebra.commutator K L).toSubmodule = Module.finrank K L := by
    change Module.finrank K (LieAlgebra.commutator K L) = Module.finrank K L
    omega
  have htop_sub : (LieAlgebra.commutator K L).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq h3
  have hcomm_top : LieAlgebra.commutator K L = ⊤ := by
    rwa [← LieSubmodule.toSubmodule_inj]
  have h_all_top : ∀ k : ℕ, _root_.LieAlgebra.derivedSeries K L k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [_root_.LieAlgebra.derivedSeries_def] at ih ⊢
      rw [_root_.LieAlgebra.derivedSeriesOfIdeal_succ, ih]
      exact hcomm_top
  obtain ⟨k, hk_bot⟩ := (_root_.LieAlgebra.isSolvable_iff K L).mp hs
  have htop_eq_bot : (⊤ : LieIdeal K L) = ⊥ := (h_all_top k).symm.trans hk_bot
  have hsub_eq_bot : (⊤ : Submodule K L) = ⊥ :=
    congr_arg LieSubmodule.toSubmodule htop_eq_bot
  have hfin0 : Module.finrank K L = 0 := by
    rw [← finrank_top K L, hsub_eq_bot, finrank_bot]
  omega

/-! ### 2. Basis Characterizations for 1-Dimensional Commutator (`arXiv:2505.19975v1`, Sec. 4.1) -/

/-- When `Module.finrank K L = 3` and `Module.finrank K (LieAlgebra.commutator K L) = 1`, there
exists a basis `B : Module.Basis (Fin 3) K L` such that `B 0` spans the center of `L` and
`⁅B 1, B 2⁆ ≠ 0` spans the commutator ideal of `L`. -/
private theorem exists_center_basis_of_finrank_commutator_eq_one
    (hdim : Module.finrank K L = 3)
    (hcomm : Module.finrank K (LieAlgebra.commutator K L) = 1) :
    ∃ B : Module.Basis (Fin 3) K L,
      B 0 ∈ _root_.LieAlgebra.center K L ∧
      ⁅B 1, B 2⁆ ≠ 0 ∧
      (LieAlgebra.commutator K L).toSubmodule = Submodule.span K {⁅B 1, B 2⁆} ∧
      (_root_.LieAlgebra.center K L).toSubmodule = Submodule.span K {B 0} := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have hnot_ab : ¬ IsLieAbelian L := by
    rw [LieAlgebra.abelian_iff_dim_comm_zero (K := K), hcomm]
    exact one_ne_zero
  have hex : ∃ x y : L, ⁅x, y⁆ ≠ 0 := by
    by_contra! hall
    exact hnot_ab ⟨hall⟩
  obtain ⟨x, y, hv₀⟩ := hex
  set v₀ : L := ⁅x, y⁆
  have hv₀_mem : v₀ ∈ (LieAlgebra.commutator K L).toSubmodule :=
    LieAlgebra.lie_mem_commutator x y
  have hspan_v₀ : (LieAlgebra.commutator K L).toSubmodule = Submodule.span K {v₀} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hv₀]
      exact hcomm.symm
  have hli_xy : LinearIndependent K ![x, y] :=
    LieAlgebra.linearIndependent_of_bracket_ne_zero x y hv₀
  let B₀ : Module.Basis (Fin 3) K L := mkFinCons_from_linIndep hli_xy hdim
  set z : L := B₀ 0
  have hB₀1 : B₀ 1 = x := mkFinCons_from_linIndep_succ hli_xy hdim 0
  have hB₀2 : B₀ 2 = y := mkFinCons_from_linIndep_succ hli_xy hdim 1
  have hzx_mem : ⁅z, x⁆ ∈ Submodule.span K {v₀} := by
    rw [← hspan_v₀]
    exact LieAlgebra.lie_mem_commutator z x
  have hzy_mem : ⁅z, y⁆ ∈ Submodule.span K {v₀} := by
    rw [← hspan_v₀]
    exact LieAlgebra.lie_mem_commutator z y
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp hzx_mem
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hzy_mem
  set w : L := z - q • x + p • y
  have hyx : ⁅y, x⁆ = -v₀ := by rw [← lie_skew]
  have hwx : ⁅w, x⁆ = 0 := by
    change ⁅z - q • x + p • y, x⁆ = 0
    rw [add_lie, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, sub_zero, ← hp, hyx,
      smul_neg, add_neg_cancel]
  have hwy : ⁅w, y⁆ = 0 := by
    change ⁅z - q • x + p • y, y⁆ = 0
    rw [add_lie, sub_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, ← hq]
    exact sub_self (q • v₀)
  have hwz : ⁅w, z⁆ = 0 := by
    have hz_eq : z = w + q • x - p • y := by
      simp [w]; abel
    conv_lhs => rw [hz_eq]
    rw [lie_sub, lie_add, lie_smul, lie_smul, lie_self, hwx, hwy,
      smul_zero, smul_zero, add_zero, sub_zero]
  have hw_center : w ∈ _root_.LieAlgebra.center K L := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro u
    have hu : u = B₀.repr u 0 • z + B₀.repr u 1 • x + B₀.repr u 2 • y := by
      have hsum := B₀.sum_repr u
      rw [Fin.sum_univ_three, hB₀1, hB₀2] at hsum
      exact hsum.symm
    rw [← lie_skew, hu]
    simp [hwz, hwx, hwy]
  have hli_wxy : LinearIndependent K ![w, x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • w + g 1 • x + g 2 • y = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hcomb :
        g 0 • B₀ 0 + (g 1 - g 0 * q) • B₀ 1 + (g 2 + g 0 * p) • B₀ 2 = 0 := by
      calc g 0 • B₀ 0 + (g 1 - g 0 * q) • B₀ 1 + (g 2 + g 0 * p) • B₀ 2
          = g 0 • (z - q • x + p • y) + g 1 • x + g 2 • y := by
            rw [hB₀1, hB₀2, sub_smul, add_smul, smul_add, smul_sub, mul_smul, mul_smul]
            abel
        _ = 0 := hg'
    have hg0 : g 0 = 0 := by
      simpa using congr_arg (fun u ↦ B₀.repr u 0) hcomb
    have hg1 : g 1 = 0 := by
      have h1 : g 1 - g 0 * q = 0 := by
        simpa using congr_arg (fun u ↦ B₀.repr u 1) hcomb
      simpa [hg0] using h1
    have hg2 : g 2 = 0 := by
      have h2 : g 2 + g 0 * p = 0 := by
        simpa using congr_arg (fun u ↦ B₀.repr u 2) hcomb
      simpa [hg0] using h2
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  let B : Module.Basis (Fin 3) K L :=
    _root_.basisOfLinearIndependentOfCardEqFinrank hli_wxy (by rw [Fintype.card_fin, hdim])
  have hB0 : B 0 = w := by simp [B]
  have hB1 : B 1 = x := by simp [B]
  have hB2 : B 2 = y := by simp [B]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rwa [hB0]
  · rw [hB1, hB2]
    exact hv₀
  · rw [hB1, hB2]
    exact hspan_v₀
  · apply le_antisymm
    · intro u hu
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hu
      have hu_eq : u = B.repr u 0 • w + B.repr u 1 • x + B.repr u 2 • y := by
        have hsum := B.sum_repr u
        rw [Fin.sum_univ_three, hB0, hB1, hB2] at hsum
        exact hsum.symm
      have hu1 : B.repr u 1 = 0 := by
        have h1 : ⁅y, u⁆ = 0 := hu y
        rw [hu_eq, lie_add, lie_add, lie_smul, lie_smul, lie_smul, ← lie_skew y w, hwy,
          neg_zero, smul_zero, zero_add, hyx, lie_self, smul_zero, add_zero, smul_neg,
          neg_eq_zero, smul_eq_zero] at h1
        exact h1.resolve_right hv₀
      have hu2 : B.repr u 2 = 0 := by
        have h2 : ⁅x, u⁆ = 0 := hu x
        rw [hu_eq, lie_add, lie_add, lie_smul, lie_smul, lie_smul, ← lie_skew x w, hwx,
          neg_zero, smul_zero, zero_add, lie_self, smul_zero, zero_add, smul_eq_zero] at h2
        exact h2.resolve_right hv₀
      have hu_w : u = B.repr u 0 • B 0 := by
        conv_lhs => rw [hu_eq]
        rw [hB0, hu1, hu2, zero_smul, zero_smul, add_zero, add_zero]
      rw [hu_w]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, hB0]
      exact hw_center

/-- In any 3-dimensional Lie algebra `L` with a 1-dimensional commutator ideal, the center is also
1-dimensional. -/
theorem finrank_center_eq_one_of_finrank_commutator_eq_one
    (hdim : Module.finrank K L = 3)
    (hcomm : Module.finrank K (LieAlgebra.commutator K L) = 1) :
    Module.finrank K (_root_.LieAlgebra.center K L) = 1 := by
  obtain ⟨B, _, _, _, hcent⟩ := exists_center_basis_of_finrank_commutator_eq_one hdim hcomm
  change Module.finrank K (_root_.LieAlgebra.center K L).toSubmodule = 1
  rw [hcent, finrank_span_singleton (B.ne_zero 0)]

/-- **Heisenberg basis characterization for 3-dimensional Lie algebras with 1-dimensional
commutator containing the center** (`arXiv:2505.19975v1`, Section 4.1). -/
lemma case1_center_le :
    (Module.finrank K L = 3 ∧
      Module.finrank K (LieAlgebra.commutator K L) = 1 ∧
      _root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L) ↔
    ∃ B : Module.Basis (Fin 3) K L,
      ⁅B 1, B 2⁆ = B 0 ∧ ⁅B 0, B 1⁆ = 0 ∧ ⁅B 0, B 2⁆ = 0 := by
  constructor
  · rintro ⟨hdim, hcomm, hzc⟩
    have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
    obtain ⟨B, hB0_cent, hv₀, hcomm_span, _⟩ :=
      exists_center_basis_of_finrank_commutator_eq_one hdim hcomm
    set v₀ : L := ⁅B 1, B 2⁆
    have hB0_mem : B 0 ∈ Submodule.span K {v₀} := by
      rw [← hcomm_span]
      exact hzc hB0_cent
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hB0_mem
    have hr_ne : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr
      exact B.ne_zero 0 hr.symm
    have hv₀_eq : v₀ = r⁻¹ • B 0 := by
      rw [← hr, inv_smul_smul₀ hr_ne]
    have hv₀_cent : v₀ ∈ _root_.LieAlgebra.center K L := by
      rw [hv₀_eq]
      exact Submodule.smul_mem _ _ hB0_cent
    rw [LieModule.mem_maxTrivSubmodule] at hv₀_cent
    have hli : LinearIndependent K ![v₀, B 1, B 2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg' : (g 0 * r⁻¹) • B 0 + g 1 • B 1 + g 2 • B 2 = 0 := by
        have hsum : g 0 • v₀ + g 1 • B 1 + g 2 • B 2 = 0 := by
          simpa [Fin.sum_univ_three] using hg
        rwa [hv₀_eq, smul_smul] at hsum
      fin_cases i
      · have h0 : g 0 * r⁻¹ = 0 := by
          simpa using congr_arg (fun u ↦ B.repr u 0) hg'
        exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hr_ne)
      · simpa using congr_arg (fun u ↦ B.repr u 1) hg'
      · simpa using congr_arg (fun u ↦ B.repr u 2) hg'
    let B' : Module.Basis (Fin 3) K L :=
      _root_.basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    have hB'0 : B' 0 = v₀ := by simp [B']
    have hB'1 : B' 1 = B 1 := by simp [B']
    have hB'2 : B' 2 = B 2 := by simp [B']
    refine ⟨B', ?_, ?_, ?_⟩
    · rw [hB'0, hB'1, hB'2]
    · rw [hB'0, hB'1, ← lie_skew, hv₀_cent (B 1), neg_zero]
    · rw [hB'0, hB'2, ← lie_skew, hv₀_cent (B 2), neg_zero]
  · rintro ⟨B, h12, h01, h02⟩
    let e : L ≃ₗ⁅K⁆ Heisenberg K := Heisenberg.equivOfBasis B h12 h01 h02
    refine ⟨?_, ?_, ?_⟩
    · exact e.toLinearEquiv.finrank_eq.trans Heisenberg.finrank_eq
    · exact (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans Heisenberg.finrank_commutator
    · exact (LieEquiv.center_le_commutator_iff e).mpr Heisenberg.center_le_commutator

/-- **Basis characterization for 3-dimensional Lie algebras with 1-dimensional commutator not
containing the center (`𝔞𝔣𝔣(K) ⊕ K`)** (`arXiv:2505.19975v1`, Section 4.1). -/
lemma case1_not_center_le :
    (Module.finrank K L = 3 ∧
      Module.finrank K (LieAlgebra.commutator K L) = 1 ∧
      ¬ (_root_.LieAlgebra.center K L ≤ LieAlgebra.commutator K L)) ↔
    ∃ B : Module.Basis (Fin 3) K L,
      ⁅B 0, B 1⁆ = 0 ∧ ⁅B 0, B 2⁆ = 0 ∧ ⁅B 1, B 2⁆ = B 1 := by
  constructor
  · rintro ⟨hdim, hcomm, hnzc⟩
    have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
    obtain ⟨B, hB0_cent, hv₀, hcomm_span, hcent_span⟩ :=
      exists_center_basis_of_finrank_commutator_eq_one hdim hcomm
    set w : L := B 0
    set x : L := B 1
    set y : L := B 2
    set v₀ : L := ⁅x, y⁆
    have hw_cent : ∀ u : L, ⁅w, u⁆ = 0 := by
      intro u
      rw [LieModule.mem_maxTrivSubmodule] at hB0_cent
      rw [← lie_skew, hB0_cent u, neg_zero]
    set a₀ : K := B.repr v₀ 0
    set a₁ : K := B.repr v₀ 1
    set a₂ : K := B.repr v₀ 2
    have hv₀_eq : v₀ = a₀ • w + a₁ • x + a₂ • y := by
      have hsum := B.sum_repr v₀
      rw [Fin.sum_univ_three] at hsum
      exact hsum.symm
    have hnot_both_zero : ¬ (a₁ = 0 ∧ a₂ = 0) := by
      rintro ⟨ha₁, ha₂⟩
      apply hnzc
      have hv₀_w : v₀ = a₀ • w := by
        rw [hv₀_eq, ha₁, ha₂, zero_smul, zero_smul, add_zero, add_zero]
      have ha₀ : a₀ ≠ 0 := by
        intro ha₀0
        rw [ha₀0, zero_smul] at hv₀_w
        exact hv₀ hv₀_w
      have hw_v₀ : w = a₀⁻¹ • v₀ := by
        rw [hv₀_w, inv_smul_smul₀ ha₀]
      rw [← LieSubmodule.toSubmodule_le_toSubmodule, hcent_span, hcomm_span,
        Submodule.span_singleton_le_iff_mem, hw_v₀]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hxv₀ : ⁅x, v₀⁆ = a₂ • v₀ := by
      conv_lhs => rw [hv₀_eq]
      rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, ← lie_skew x w, hw_cent x, neg_zero,
        smul_zero, lie_self, smul_zero, add_zero, zero_add]
    have hyv₀ : ⁅y, v₀⁆ = (-a₁) • v₀ := by
      conv_lhs => rw [hv₀_eq]
      rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, ← lie_skew y w, hw_cent y, neg_zero,
        smul_zero, zero_add, lie_self, smul_zero, add_zero, ← lie_skew y x, smul_neg, ← neg_smul]
    by_cases ha₂ : a₂ = 0
    · have ha₁ : a₁ ≠ 0 := fun ha₁ ↦ hnot_both_zero ⟨ha₁, ha₂⟩
      set b₂ : L := a₁⁻¹ • y
      have hli : LinearIndependent K ![w, v₀, b₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hg' : g 0 • w + g 1 • v₀ + g 2 • (a₁⁻¹ • y) = 0 := by
          simpa [Fin.sum_univ_three, b₂] using hg
        have hcomb :
            (g 0 + g 1 * a₀) • B 0 + (g 1 * a₁) • B 1 + (g 1 * a₂ + g 2 * a₁⁻¹) • B 2 = 0 := by
          calc (g 0 + g 1 * a₀) • B 0 + (g 1 * a₁) • B 1 + (g 1 * a₂ + g 2 * a₁⁻¹) • B 2
              = g 0 • w + g 1 • (a₀ • w + a₁ • x + a₂ • y) + g 2 • (a₁⁻¹ • y) := by
                change (g 0 + g 1 * a₀) • w + (g 1 * a₁) • x + (g 1 * a₂ + g 2 * a₁⁻¹) • y = _
                rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul, mul_smul, mul_smul]
                abel
            _ = 0 := by rw [← hv₀_eq, hg']
        have hg1 : g 1 = 0 := by
          have h1 : g 1 * a₁ = 0 := by
            simpa using congr_arg (fun u ↦ B.repr u 1) hcomb
          exact (mul_eq_zero.mp h1).resolve_right ha₁
        have hg2 : g 2 = 0 := by
          have h2 : g 1 * a₂ + g 2 * a₁⁻¹ = 0 := by
            simpa using congr_arg (fun u ↦ B.repr u 2) hcomb
          rw [hg1, zero_mul, zero_add] at h2
          exact (mul_eq_zero.mp h2).resolve_right (inv_ne_zero ha₁)
        have hg0 : g 0 = 0 := by
          have h0 : g 0 + g 1 * a₀ = 0 := by
            simpa using congr_arg (fun u ↦ B.repr u 0) hcomb
          simpa [hg1] using h0
        fin_cases i
        · exact hg0
        · exact hg1
        · exact hg2
      let B' : Module.Basis (Fin 3) K L :=
        _root_.basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
      have hB'0 : B' 0 = w := by simp [B']
      have hB'1 : B' 1 = v₀ := by simp [B']
      have hB'2 : B' 2 = b₂ := by simp [B']
      refine ⟨B', ?_, ?_, ?_⟩
      · rw [hB'0, hw_cent]
      · rw [hB'0, hw_cent]
      · rw [hB'1, hB'2]
        change ⁅v₀, a₁⁻¹ • y⁆ = v₀
        rw [lie_smul, ← lie_skew, hyv₀, neg_smul, neg_neg, inv_smul_smul₀ ha₁]
    · have hna₂ : -a₂ ≠ 0 := neg_ne_zero.mpr ha₂
      set b₂ : L := (-a₂)⁻¹ • x
      have hli : LinearIndependent K ![w, v₀, b₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hg' : g 0 • w + g 1 • v₀ + g 2 • ((-a₂)⁻¹ • x) = 0 := by
          simpa [Fin.sum_univ_three, b₂] using hg
        have hcomb :
            (g 0 + g 1 * a₀) • B 0 + (g 1 * a₁ + g 2 * (-a₂)⁻¹) • B 1 +
              (g 1 * a₂) • B 2 = 0 := by
          calc (g 0 + g 1 * a₀) • B 0 + (g 1 * a₁ + g 2 * (-a₂)⁻¹) • B 1 +
                (g 1 * a₂) • B 2
              = g 0 • w + g 1 • (a₀ • w + a₁ • x + a₂ • y) + g 2 • ((-a₂)⁻¹ • x) := by
                change (g 0 + g 1 * a₀) • w + (g 1 * a₁ + g 2 * (-a₂)⁻¹) • x +
                  (g 1 * a₂) • y = _
                rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul, mul_smul, mul_smul]
                abel
            _ = 0 := by rw [← hv₀_eq, hg']
        have hg1 : g 1 = 0 := by
          have h2 : g 1 * a₂ = 0 := by
            simpa using congr_arg (fun u ↦ B.repr u 2) hcomb
          exact (mul_eq_zero.mp h2).resolve_right ha₂
        have hg2 : g 2 = 0 := by
          have h1 : g 1 * a₁ + g 2 * (-a₂)⁻¹ = 0 := by
            simpa using congr_arg (fun u ↦ B.repr u 1) hcomb
          rw [hg1, zero_mul, zero_add] at h1
          exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hna₂)
        have hg0 : g 0 = 0 := by
          have h0 : g 0 + g 1 * a₀ = 0 := by
            simpa using congr_arg (fun u ↦ B.repr u 0) hcomb
          simpa [hg1] using h0
        fin_cases i
        · exact hg0
        · exact hg1
        · exact hg2
      let B' : Module.Basis (Fin 3) K L :=
        _root_.basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
      have hB'0 : B' 0 = w := by simp [B']
      have hB'1 : B' 1 = v₀ := by simp [B']
      have hB'2 : B' 2 = b₂ := by simp [B']
      refine ⟨B', ?_, ?_, ?_⟩
      · rw [hB'0, hw_cent]
      · rw [hB'0, hw_cent]
      · rw [hB'1, hB'2]
        change ⁅v₀, (-a₂)⁻¹ • x⁆ = v₀
        rw [lie_smul, ← lie_skew, hxv₀, ← neg_smul, inv_smul_smul₀ hna₂]
  · rintro ⟨B, h01, h02, h12⟩
    let e : L ≃ₗ⁅K⁆ AffinePlusAbelian K := AffinePlusAbelian.equivOfBasis B h01 h02 h12
    refine ⟨?_, ?_, ?_⟩
    · exact e.toLinearEquiv.finrank_eq.trans AffinePlusAbelian.finrank_eq
    · exact (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans AffinePlusAbelian.finrank_commutator
    · intro hle
      exact AffinePlusAbelian.not_center_le_commutator
        ((LieEquiv.center_le_commutator_iff e).mp hle)

/-! ### 3. Basis Characterization for 2-Dimensional Commutator (`arXiv:2505.19975v1`, Sec. 4.1) -/

/-- If `B : Module.Basis (Fin 3) K L` is a basis such that `⁅B 0, B 1⁆`, `⁅B 0, B 2⁆`, and
`⁅B 1, B 2⁆` all belong to a submodule `S ≤ L`, then `(LieAlgebra.commutator K L).toSubmodule ≤ S`.
-/
private lemma commutator_le_of_basis_brackets_mem (B : Module.Basis (Fin 3) K L)
    (S : Submodule K L) (h01 : ⁅B 0, B 1⁆ ∈ S) (h02 : ⁅B 0, B 2⁆ ∈ S) (h12 : ⁅B 1, B 2⁆ ∈ S) :
    (LieAlgebra.commutator K L).toSubmodule ≤ S := by
  rw [LieAlgebra.commutator_eq_span, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  have hx : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
    conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
  have hy : y = B.repr y 0 • B 0 + B.repr y 1 • B 1 + B.repr y 2 • B 2 := by
    conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_three]
  have h10 : ⁅B 1, B 0⁆ = -⁅B 0, B 1⁆ := by rw [← lie_skew]
  have h20 : ⁅B 2, B 0⁆ = -⁅B 0, B 2⁆ := by rw [← lie_skew]
  have h21 : ⁅B 2, B 1⁆ = -⁅B 1, B 2⁆ := by rw [← lie_skew]
  rw [SetLike.mem_coe, hx, hy]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h10, h20, h21,
    smul_neg, smul_zero, add_zero, zero_add]
  repeat' first
    | apply Submodule.add_mem
    | apply Submodule.neg_mem
    | apply Submodule.smul_mem
    | exact h01
    | exact h02
    | exact h12

/-- **For a 3-dimensional Lie algebra `L` with a 2-dimensional commutator ideal, the commutator
ideal is abelian** (`arXiv:2505.19975v1`, Section 4.1). -/
theorem isLieAbelian_commutator_of_finrank_eq_two
    (hdim : Module.finrank K L = 3)
    (hcomm : Module.finrank K (LieAlgebra.commutator K L) = 2) :
    IsLieAbelian (LieAlgebra.commutator K L) := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  set C := LieAlgebra.commutator K L
  rcases Dim2.abelian_or_basis hcomm with hab | ⟨B_C, hB_C⟩
  · exact hab
  · exfalso
    set u : L := (B_C 0 : L)
    set v : L := (B_C 1 : L)
    have huv : ⁅u, v⁆ = v := congr_arg Subtype.val hB_C
    have hcomp : (Subtype.val ∘ B_C : Fin 2 → L) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    have hli_uv : LinearIndependent K ![u, v] := by
      rw [← hcomp]
      exact (LinearIndependent.iff_in_submodule C.toSubmodule (f := B_C)).mp B_C.linearIndependent
    let B₀ : Module.Basis (Fin 3) K L := mkFinCons_from_linIndep hli_uv hdim
    set e : L := B₀ 0
    have hB₀1 : B₀ 1 = u := mkFinCons_from_linIndep_succ hli_uv hdim 0
    have hB₀2 : B₀ 2 = v := mkFinCons_from_linIndep_succ hli_uv hdim 1
    let eu : C := ⟨⁅e, u⁆, LieAlgebra.lie_mem_commutator e u⟩
    let ev : C := ⟨⁅e, v⁆, LieAlgebra.lie_mem_commutator e v⟩
    set a : K := B_C.repr eu 0
    set b : K := B_C.repr eu 1
    set c : K := B_C.repr ev 0
    set d : K := B_C.repr ev 1
    have heu_C : eu = a • B_C 0 + b • B_C 1 := by
      have hsum := B_C.sum_repr eu
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    have hev_C : ev = c • B_C 0 + d • B_C 1 := by
      have hsum := B_C.sum_repr ev
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    have heu : ⁅e, u⁆ = a • u + b • v := congr_arg Subtype.val heu_C
    have hev : ⁅e, v⁆ = c • u + d • v := congr_arg Subtype.val hev_C
    have hjac : ⁅e, ⁅u, v⁆⁆ = ⁅⁅e, u⁆, v⁆ + ⁅u, ⁅e, v⁆⁆ := leibniz_lie e u v
    simp only [huv, heu, hev, add_lie, smul_lie, lie_add, lie_smul, lie_self,
      smul_zero, add_zero, zero_add] at hjac
    have hjac_C : c • B_C 0 + d • B_C 1 = a • B_C 1 + d • B_C 1 :=
      Subtype.ext hjac
    have hc0 : c = 0 := by
      simpa using congr_arg (fun w ↦ B_C.repr w 0) hjac_C
    have ha0 : a = 0 := by
      have h1 : d = a + d := by
        simpa using congr_arg (fun w ↦ B_C.repr w 1) hjac_C
      linear_combination -h1
    have heu' : ⁅B₀ 0, B₀ 1⁆ ∈ Submodule.span K {v} := by
      rw [hB₀1, heu, ha0, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hev' : ⁅B₀ 0, B₀ 2⁆ ∈ Submodule.span K {v} := by
      rw [hB₀2, hev, hc0, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have huv' : ⁅B₀ 1, B₀ 2⁆ ∈ Submodule.span K {v} := by
      rw [hB₀1, hB₀2, huv]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hC_le : C.toSubmodule ≤ Submodule.span K {v} :=
      commutator_le_of_basis_brackets_mem B₀ (Submodule.span K {v}) heu' hev' huv'
    have hu_mem : u ∈ Submodule.span K {v} := hC_le (B_C 0).2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hrC : r • B_C 1 = B_C 0 := Subtype.ext hr
    have h10 : (1 : K) = 0 := by
      simpa using congr_arg (fun w ↦ B_C.repr w 0) hrC.symm
    exact one_ne_zero h10

/-- If `x ≠ 0` and `![x, y]` is not linearly independent over a field `K`, then `y` is a scalar
multiple of `x`. -/
private lemma exists_eq_smul_of_not_linearIndependent {x y : L} (hx : x ≠ 0)
    (h : ¬ LinearIndependent K ![x, y]) : ∃ c : K, y = c • x := by
  by_contra! hne
  apply h
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • x + g 1 • y = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hne (-(g 1)⁻¹ * g 0)
    have hy : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg'
    calc y = (g 1)⁻¹ • (g 1 • y) := (inv_smul_smul₀ h1 y).symm
      _ = (g 1)⁻¹ • -(g 0 • x) := by rw [hy]
      _ = (-(g 1)⁻¹ * g 0) • x := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
  fin_cases i
  · rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg'
    exact hg'.resolve_right hx
  · exact hg1

/-- **Basis characterization for 3-dimensional Lie algebras with 2-dimensional commutator ideal**
(`arXiv:2505.19975v1`, Section 4.1). -/
lemma case2 :
    Module.finrank K L = 3 ∧ Module.finrank K (LieAlgebra.commutator K L) = 2 ↔
    (∃ B : Module.Basis (Fin 3) K L, ⁅B 0, B 1⁆ = B 1 ∧ ⁅B 0, B 2⁆ = B 2 ∧ ⁅B 1, B 2⁆ = 0) ∨
    (∃ B : Module.Basis (Fin 3) K L, ⁅B 0, B 1⁆ = B 2 ∧ ⁅B 1, B 2⁆ = 0 ∧
      ∃ α : K, α ≠ 0 ∧ ⁅B 0, B 2⁆ = α • B 1) ∨
    (∃ B : Module.Basis (Fin 3) K L, ⁅B 0, B 1⁆ = B 2 ∧ ⁅B 1, B 2⁆ = 0 ∧
      ∃ α : K, α ≠ 0 ∧ ⁅B 0, B 2⁆ = α • B 1 + B 2) := by
  constructor
  · rintro ⟨hdim, hcomm⟩
    have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
    have habC : IsLieAbelian (LieAlgebra.commutator K L) :=
      isLieAbelian_commutator_of_finrank_eq_two hdim hcomm
    set C := LieAlgebra.commutator K L
    have hC_lie : ∀ {x y : L}, x ∈ C → y ∈ C → ⁅x, y⁆ = 0 := by
      intro x y hx hy
      exact congr_arg Subtype.val (trivial_lie_zero C C ⟨x, hx⟩ ⟨y, hy⟩)
    let B_C : Module.Basis (Fin 2) K C := Module.finBasisOfFinrankEq K C hcomm
    set u : L := (B_C 0 : L)
    set v : L := (B_C 1 : L)
    have hcomp : (Subtype.val ∘ B_C : Fin 2 → L) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    have hli_uv : LinearIndependent K ![u, v] := by
      rw [← hcomp]
      exact (LinearIndependent.iff_in_submodule C.toSubmodule (f := B_C)).mp B_C.linearIndependent
    let B₀ : Module.Basis (Fin 3) K L := mkFinCons_from_linIndep hli_uv hdim
    set e : L := B₀ 0
    have hB₀1 : B₀ 1 = u := mkFinCons_from_linIndep_succ hli_uv hdim 0
    have hB₀2 : B₀ 2 = v := mkFinCons_from_linIndep_succ hli_uv hdim 1
    by_cases hex : ∃ w : C, LinearIndependent K ![(w : L), ⁅e, (w : L)⁆]
    · obtain ⟨w, hli_w⟩ := hex
      set w₁ : L := (w : L)
      set w₂ : L := ⁅e, w₁⁆
      let w' : C := ⟨w₂, LieAlgebra.lie_mem_commutator e w₁⟩
      have hli_wC : LinearIndependent K ![w, w'] := by
        apply (LinearIndependent.iff_in_submodule C.toSubmodule (f := ![w, w'])).mpr
        convert hli_w using 1
        ext i; fin_cases i <;> rfl
      let B_W : Module.Basis (Fin 2) K C :=
        _root_.basisOfLinearIndependentOfCardEqFinrank hli_wC (by rw [Fintype.card_fin, hcomm])
      have hB_W0 : B_W 0 = w := by simp [B_W]
      have hB_W1 : B_W 1 = w' := by simp [B_W]
      have hli_scaled :
          ∀ {c d : K}, c ≠ 0 → d ≠ 0 → LinearIndependent K ![c • e, w₁, d • w₂] := by
        intro c d hc hd
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hg' : (g 0 * c) • e + (g 1 • w₁ + (g 2 * d) • w₂) = 0 := by
          have hsum : g 0 • (c • e) + g 1 • w₁ + g 2 • (d • w₂) = 0 := by
            simpa [Fin.sum_univ_three] using hg
          rw [smul_smul, smul_smul, add_assoc] at hsum
          exact hsum
        let z_C : C := g 1 • w + (g 2 * d) • w'
        have hz_C : g 1 • w₁ + (g 2 * d) • w₂ = B_C.repr z_C 0 • B₀ 1 + B_C.repr z_C 1 • B₀ 2 := by
          have hsum := B_C.sum_repr z_C
          rw [Fin.sum_univ_two] at hsum
          have hval := congr_arg Subtype.val hsum.symm
          simpa [z_C, hB₀1, hB₀2, u, v, w₁, w₂, w'] using hval
        have hcomb : (g 0 * c) • B₀ 0 + B_C.repr z_C 0 • B₀ 1 + B_C.repr z_C 1 • B₀ 2 = 0 := by
          rw [add_assoc]
          exact hz_C ▸ hg'
        have hg0 : g 0 = 0 := by
          have h0 : g 0 * c = 0 := by
            simpa using congr_arg (fun x ↦ B₀.repr x 0) hcomb
          exact (mul_eq_zero.mp h0).resolve_right hc
        have hgw : g 1 • w₁ + (g 2 * d) • w₂ = 0 := by
          simpa [hg0] using hg'
        have hli_iff := Fintype.linearIndependent_iff.mp hli_w ![g 1, g 2 * d]
          (by simpa [Fin.sum_univ_two] using hgw)
        fin_cases i
        · exact hg0
        · exact hli_iff 0
        · exact (mul_eq_zero.mp (hli_iff 1)).resolve_right hd
      let ew₂ : C := ⟨⁅e, w₂⁆, LieAlgebra.lie_mem_commutator e w₂⟩
      set α₀ : K := B_W.repr ew₂ 0
      set β₀ : K := B_W.repr ew₂ 1
      have hew₂_C : ew₂ = α₀ • B_W 0 + β₀ • B_W 1 := by
        have hsum := B_W.sum_repr ew₂
        rw [Fin.sum_univ_two] at hsum
        exact hsum.symm
      have hew₂ : ⁅e, w₂⁆ = α₀ • w₁ + β₀ • w₂ := by
        have hval := congr_arg Subtype.val hew₂_C
        simpa [ew₂, hB_W0, hB_W1, w₁, w₂, w'] using hval
      let B₁ : Module.Basis (Fin 3) K L :=
        _root_.basisOfLinearIndependentOfCardEqFinrank
          (hli_scaled one_ne_zero one_ne_zero) (by rw [Fintype.card_fin, hdim])
      have hB₁0 : B₁ 0 = e := by simp [B₁]
      have hB₁1 : B₁ 1 = w₁ := by simp [B₁]
      have hB₁2 : B₁ 2 = w₂ := by simp [B₁]
      have hα₀ : α₀ ≠ 0 := by
        intro hα0
        have h01 : ⁅B₁ 0, B₁ 1⁆ ∈ Submodule.span K {w₂} := by
          rw [hB₁0, hB₁1]
          exact Submodule.subset_span (Set.mem_singleton w₂)
        have h02 : ⁅B₁ 0, B₁ 2⁆ ∈ Submodule.span K {w₂} := by
          rw [hB₁0, hB₁2, hew₂, hα0, zero_smul, zero_add]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w₂))
        have h12 : ⁅B₁ 1, B₁ 2⁆ ∈ Submodule.span K {w₂} := by
          rw [hB₁1, hB₁2, hC_lie w.2 w'.2]
          exact Submodule.zero_mem _
        have hC_le : C.toSubmodule ≤ Submodule.span K {w₂} :=
          commutator_le_of_basis_brackets_mem B₁ (Submodule.span K {w₂}) h01 h02 h12
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hC_le w.2)
        have hrW : r • B_W 1 = B_W 0 := by
          rw [hB_W0, hB_W1]
          exact Subtype.ext hr
        have h10 : (1 : K) = 0 := by
          simpa using congr_arg (fun z ↦ B_W.repr z 0) hrW.symm
        exact one_ne_zero h10
      by_cases hβ₀ : β₀ = 0
      · right; left
        refine ⟨B₁, ?_, ?_, α₀, hα₀, ?_⟩
        · rw [hB₁0, hB₁1, hB₁2]
        · rw [hB₁1, hB₁2, hC_lie w.2 w'.2]
        · rw [hB₁0, hB₁1, hB₁2, hew₂, hβ₀, zero_smul, add_zero]
      · right; right
        have hβ₀_inv : β₀⁻¹ ≠ 0 := inv_ne_zero hβ₀
        let B₂ : Module.Basis (Fin 3) K L :=
          _root_.basisOfLinearIndependentOfCardEqFinrank
            (hli_scaled hβ₀_inv hβ₀_inv) (by rw [Fintype.card_fin, hdim])
        have hB₂0 : B₂ 0 = β₀⁻¹ • e := by simp [B₂]
        have hB₂1 : B₂ 1 = w₁ := by simp [B₂]
        have hB₂2 : B₂ 2 = β₀⁻¹ • w₂ := by simp [B₂]
        refine ⟨B₂, ?_, ?_, β₀⁻¹ * β₀⁻¹ * α₀,
          mul_ne_zero (mul_ne_zero hβ₀_inv hβ₀_inv) hα₀, ?_⟩
        · rw [hB₂0, hB₂1, hB₂2, smul_lie]
        · rw [hB₂1, hB₂2, lie_smul, hC_lie w.2 w'.2, smul_zero]
        · rw [hB₂0, hB₂1, hB₂2, smul_lie, lie_smul, hew₂, smul_add, smul_add,
            smul_smul, smul_smul, smul_smul, smul_smul,
            mul_assoc β₀⁻¹ β₀⁻¹ β₀, inv_mul_cancel₀ hβ₀, mul_one]
    · push Not at hex
      left
      have hu_ne : u ≠ 0 := by
        intro hu0
        exact B_C.ne_zero 0 (Subtype.ext hu0)
      have hv_ne : v ≠ 0 := by
        intro hv0
        exact B_C.ne_zero 1 (Subtype.ext hv0)
      have huv_ne : (B_C 0 + B_C 1 : C) ≠ 0 := by
        intro huv0
        have h0 : (1 : K) = 0 := by
          simpa using congr_arg (fun z ↦ B_C.repr z 0) huv0
        exact one_ne_zero h0
      have huv_val_ne : ((B_C 0 + B_C 1 : C) : L) ≠ 0 :=
        fun h ↦ huv_ne (Subtype.ext h)
      obtain ⟨c₁, hc₁⟩ := exists_eq_smul_of_not_linearIndependent hu_ne (hex (B_C 0))
      obtain ⟨c₂, hc₂⟩ := exists_eq_smul_of_not_linearIndependent hv_ne (hex (B_C 1))
      obtain ⟨c₃, hc₃⟩ := exists_eq_smul_of_not_linearIndependent huv_val_ne (hex (B_C 0 + B_C 1))
      have hc₃' : c₁ • u + c₂ • v = c₃ • u + c₃ • v := by
        have hval : ⁅e, u + v⁆ = c₃ • (u + v) := hc₃
        rwa [lie_add, hc₁, hc₂, smul_add] at hval
      have hc_C : c₁ • B_C 0 + c₂ • B_C 1 = c₃ • B_C 0 + c₃ • B_C 1 :=
        Subtype.ext hc₃'
      have hc₁₃ : c₁ = c₃ := by
        simpa using congr_arg (fun z ↦ B_C.repr z 0) hc_C
      have hc₂₃ : c₂ = c₃ := by
        simpa using congr_arg (fun z ↦ B_C.repr z 1) hc_C
      have hc₁₂ : c₂ = c₁ := hc₂₃.trans hc₁₃.symm
      have hc₁_ne : c₁ ≠ 0 := by
        intro hc10
        have h01 : ⁅B₀ 0, B₀ 1⁆ ∈ (⊥ : Submodule K L) := by
          rw [hB₀1, hc₁, hc10, zero_smul]
          exact Submodule.zero_mem _
        have h02 : ⁅B₀ 0, B₀ 2⁆ ∈ (⊥ : Submodule K L) := by
          rw [hB₀2, hc₂, hc₁₂, hc10, zero_smul]
          exact Submodule.zero_mem _
        have h12 : ⁅B₀ 1, B₀ 2⁆ ∈ (⊥ : Submodule K L) := by
          rw [hB₀1, hB₀2, hC_lie (B_C 0).2 (B_C 1).2]
          exact Submodule.zero_mem _
        have hC_bot : C.toSubmodule ≤ ⊥ :=
          commutator_le_of_basis_brackets_mem B₀ ⊥ h01 h02 h12
        have hfin0 : Module.finrank K C = 0 := by
          change Module.finrank K C.toSubmodule = 0
          rw [le_bot_iff.mp hC_bot, finrank_bot]
        omega
      have hc₁_inv : c₁⁻¹ ≠ 0 := inv_ne_zero hc₁_ne
      have hli : LinearIndependent K ![c₁⁻¹ • e, u, v] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hcomb : (g 0 * c₁⁻¹) • B₀ 0 + g 1 • B₀ 1 + g 2 • B₀ 2 = 0 := by
          have hsum : g 0 • (c₁⁻¹ • e) + g 1 • u + g 2 • v = 0 := by
            simpa [Fin.sum_univ_three] using hg
          rwa [smul_smul, ← hB₀1, ← hB₀2] at hsum
        fin_cases i
        · have h0 : g 0 * c₁⁻¹ = 0 := by
            simpa using congr_arg (fun x ↦ B₀.repr x 0) hcomb
          exact (mul_eq_zero.mp h0).resolve_right hc₁_inv
        · simpa using congr_arg (fun x ↦ B₀.repr x 1) hcomb
        · simpa using congr_arg (fun x ↦ B₀.repr x 2) hcomb
      let B : Module.Basis (Fin 3) K L :=
        _root_.basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
      have hB0 : B 0 = c₁⁻¹ • e := by simp [B]
      have hB1 : B 1 = u := by simp [B]
      have hB2 : B 2 = v := by simp [B]
      refine ⟨B, ?_, ?_, ?_⟩
      · rw [hB0, hB1, smul_lie, hc₁, inv_smul_smul₀ hc₁_ne]
      · rw [hB0, hB2, smul_lie, hc₂, hc₁₂, inv_smul_smul₀ hc₁_ne]
      · rw [hB1, hB2, hC_lie (B_C 0).2 (B_C 1).2]
  · rintro (⟨B, h01, h02, h12⟩ | ⟨B, h01, h12, α, hα, h02⟩ | ⟨B, h01, h12, α, hα, h02⟩)
    · let e : L ≃ₗ⁅K⁆ Hyperbolic K := Hyperbolic.equivOfBasis B h01 h02 h12
      exact ⟨e.toLinearEquiv.finrank_eq.trans Hyperbolic.finrank_eq,
        (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans Hyperbolic.finrank_commutator⟩
    · have h02' : ⁅B 0, B 2⁆ = α • B 1 + (0 : K) • B 2 := by
        rw [h02, zero_smul, add_zero]
      let e : L ≃ₗ⁅K⁆ Family K α 0 := Family.equivOfBasis α 0 B h01 h12 h02'
      exact ⟨e.toLinearEquiv.finrank_eq.trans (Family.finrank_eq α 0),
        (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans (Family.finrank_commutator hα)⟩
    · have h02' : ⁅B 0, B 2⁆ = α • B 1 + (1 : K) • B 2 := by
        rw [h02, one_smul]
      let e : L ≃ₗ⁅K⁆ Family K α 1 := Family.equivOfBasis α 1 B h01 h12 h02'
      exact ⟨e.toLinearEquiv.finrank_eq.trans (Family.finrank_eq α 1),
        (LieAlgebra.dim_commutator_eq_of_lieEquiv e).trans (Family.finrank_commutator hα)⟩

/-! ### 4. Center Invariants for `Abelian`, `Hyperbolic`, and `Family` -/

namespace Abelian

/-- The center of `Dim3.Abelian K` is the whole algebra `⊤`. -/
theorem center_eq_top : _root_.LieAlgebra.center K (Dim3.Abelian K) = ⊤ := by
  ext x
  simp [LieModule.mem_maxTrivSubmodule]

/-- The center of `Dim3.Abelian K` has dimension `3`. -/
@[simp]
theorem finrank_center :
    Module.finrank K (_root_.LieAlgebra.center K (Dim3.Abelian K)) = 3 := by
  change Module.finrank K (_root_.LieAlgebra.center K (Dim3.Abelian K)).toSubmodule = 3
  rw [center_eq_top]
  exact (finrank_top K (Dim3.Abelian K)).trans finrank_eq

end Abelian

namespace Hyperbolic

/-- The center of `Dim3.Hyperbolic K` is trivial (`⊥`). -/
theorem center_eq_bot : _root_.LieAlgebra.center K (Hyperbolic K) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule] at hx
  have hx0 : x 0 = 0 := by
    have h := congr_fun (hx (basis K 1)) 1
    simpa using h
  have hx1 : x 1 = 0 := by
    have h := congr_fun (hx (basis K 0)) 1
    simpa using h
  have hx2 : x 2 = 0 := by
    have h := congr_fun (hx (basis K 0)) 2
    simpa using h
  change x = 0
  ext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- The center of `Dim3.Hyperbolic K` has dimension `0`. -/
@[simp]
theorem finrank_center :
    Module.finrank K (_root_.LieAlgebra.center K (Hyperbolic K)) = 0 := by
  change Module.finrank K (_root_.LieAlgebra.center K (Hyperbolic K)).toSubmodule = 0
  rw [center_eq_bot]
  exact finrank_bot K (Hyperbolic K)

end Hyperbolic

namespace Family

variable {α β : K}

/-- When `α ≠ 0`, the center of `Dim3.Family K α β` is trivial (`⊥`). -/
theorem center_eq_bot (hα : α ≠ 0) : _root_.LieAlgebra.center K (Family K α β) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule] at hx
  have hx0 : x 0 = 0 := by
    have h := congr_fun (hx (basis K α β 1)) 2
    simpa using h
  have hx2 : x 2 = 0 := by
    have h := congr_fun (hx (basis K α β 0)) 1
    have h' : x 2 * α = 0 := by simpa using h
    exact (mul_eq_zero.mp h').resolve_right hα
  have hx1 : x 1 = 0 := by
    have h := congr_fun (hx (basis K α β 0)) 2
    simpa [hx2] using h
  change x = 0
  ext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- When `α ≠ 0`, the center of `Dim3.Family K α β` has dimension `0`. -/
@[simp]
theorem finrank_center (hα : α ≠ 0) :
    Module.finrank K (_root_.LieAlgebra.center K (Family K α β)) = 0 := by
  change Module.finrank K (_root_.LieAlgebra.center K (Family K α β)).toSubmodule = 0
  rw [center_eq_bot hα]
  exact finrank_bot K (Family K α β)

end Family

end Dim3

end Papers.arxiv_2505_19975

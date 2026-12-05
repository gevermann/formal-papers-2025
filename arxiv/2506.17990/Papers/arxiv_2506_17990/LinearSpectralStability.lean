module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_17990.SpectralSubspaceDecay

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Sequences

/-!
# Discrete-Time Lyapunov Gram Matrices for Semi-Simple Marginal Matrices

This module proves the discrete-time Lyapunov / Gram matrix existence lemma used in Proposition
5 of Deplano, Grammatico, and Franceschelli, *Non-Euclidean Enriched
Contraction Theory for Monotone Operators and Monotone Dynamical Systems* (`arXiv:2506.17990v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`Papers.arxiv_2506_17990.SpectralSubspaceDecay`.

## Main declarations

- `exists_posDef_gram_of_real_matrix`: existence of a real symmetric positive definite matrix
  $G \succ 0$ satisfying $(B \boldsymbol{x})^\top G (B \boldsymbol{x}) \le \boldsymbol{x}^\top G
  \boldsymbol{x}$ whenever $B \in \mathbb{R}^{n \times n}$ has all complex eigenvalues in the
  closed unit disk and every eigenvalue on the unit circle is semi-simple.

## Source correspondence

- Section 3.B: `exists_posDef_gram_of_real_matrix`
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2506_17990

/-- If $B \in \mathbb{R}^{n \times n}$ has all complex eigenvalues in the closed unit disk and every
eigenvalue on the unit circle is semi-simple, then there exists a real symmetric positive definite
matrix $G \succ 0$ on $\mathbb{R}^n$ such that $(B \boldsymbol{x})^\top G (B \boldsymbol{x}) \le
\boldsymbol{x}^\top G \boldsymbol{x}$ for all $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem exists_posDef_gram_of_real_matrix {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ)
    (heig : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 →
      (B.map Complex.ofReal) *ᵥ v = μ • v → ‖μ‖ ≤ 1)
    (hss : ∀ (μ : ℂ) (v : Fin n → ℂ), ‖μ‖ = 1 →
      ((B.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) *ᵥ v = 0 →
        (B.map Complex.ofReal - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef ∧
      ∀ x : Fin n → ℝ, (B *ᵥ x) ⬝ᵥ (G *ᵥ (B *ᵥ x)) ≤ x ⬝ᵥ (G *ᵥ x) := by
  let B_ℂ : Matrix (Fin n) (Fin n) ℂ := B.map Complex.ofReal
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.mulVecLin B_ℂ
  have hf_indep : iSupIndep f.maxGenEigenspace := Module.End.independent_maxGenEigenspace f
  have hf_top : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  let S_fin : Set ℂ := {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥}
  have hS_finite : S_fin.Finite := Submodule.finite_ne_bot_of_iSupIndep hf_indep
  let s_unit : Finset ℂ := (hS_finite.inter_of_left {μ : ℂ | ‖μ‖ = 1}).toFinset
  let s_strict : Finset ℂ := (hS_finite.inter_of_left {μ : ℂ | ‖μ‖ ≠ 1}).toFinset
  have hs_unit_mem : ∀ μ : ℂ, μ ∈ s_unit ↔ f.maxGenEigenspace μ ≠ ⊥ ∧ ‖μ‖ = 1 := by
    intro μ; simp [s_unit, S_fin]
  have hs_strict_mem : ∀ μ : ℂ, μ ∈ s_strict ↔ f.maxGenEigenspace μ ≠ ⊥ ∧ ‖μ‖ ≠ 1 := by
    intro μ; simp [s_strict, S_fin]
  have hs_strict_lt : ∀ μ ∈ s_strict, ‖μ‖ < 1 := by
    intro μ hμ
    obtain ⟨hne_bot, hne1⟩ := (hs_strict_mem μ).mp hμ
    rw [Submodule.ne_bot_iff] at hne_bot
    obtain ⟨w, hw, hw0⟩ := hne_bot
    rw [Module.End.mem_maxGenEigenspace] at hw
    obtain ⟨m, hm⟩ := hw
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0; have : m = 0 := Nat.eq_zero_of_le_zero h0
      subst this; simp [hw0] at hm
    have hex : ∃ l : ℕ, 1 ≤ l ∧ ((f - μ • 1) ^ l) w = 0 := ⟨m, hm_pos, hm⟩
    let l₀ := Nat.find hex
    have hl₀ : 1 ≤ l₀ ∧ ((f - μ • 1) ^ l₀) w = 0 := Nat.find_spec hex
    let u : Fin n → ℂ := ((f - μ • 1) ^ (l₀ - 1)) w
    have hu0 : u ≠ 0 := by
      intro hzero
      have hlt : l₀ - 1 < l₀ := Nat.sub_lt hl₀.1 zero_lt_one
      have h1 : 1 ≤ l₀ - 1 := by
        by_contra hlt1; have : l₀ - 1 = 0 := by omega
        simp [u, this, hw0] at hzero
      exact Nat.find_min hex hlt ⟨h1, hzero⟩
    have heig_u : B_ℂ *ᵥ u = μ • u := by
      have h1 : (f - μ • 1) u = 0 := by
        have hcomp : ((f - μ • 1) * (f - μ • 1) ^ (l₀ - 1)) w = (f - μ • 1) u := rfl
        rw [← hcomp, ← pow_succ', Nat.sub_add_cancel hl₀.1]
        exact hl₀.2
      exact sub_eq_zero.mp (by
        simpa [f, Matrix.mulVecLin_apply, LinearMap.sub_apply, LinearMap.smul_apply] using h1)
    exact lt_of_le_of_ne (heig μ u hu0 heig_u) hne1
  let U_unit : Submodule ℂ (Fin n → ℂ) := ⨆ μ ∈ (s_unit : Set ℂ), f.maxGenEigenspace μ
  let U_strict : Submodule ℂ (Fin n → ℂ) := ⨆ μ ∈ (s_strict : Set ℂ), f.maxGenEigenspace μ
  have h_disj_sets : Disjoint (s_unit : Set ℂ) (s_strict : Set ℂ) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    rw [Finset.mem_coe, hs_unit_mem] at h1
    rw [Finset.mem_coe, hs_strict_mem] at h2
    exact h2.2 h1.2
  have h_disj_U : Disjoint U_unit U_strict :=
    hf_indep.disjoint_biSup_biSup' h_disj_sets s_unit.finite_toSet
  have h_sup_U : U_unit ⊔ U_strict = ⊤ := by
    rw [eq_top_iff, ← hf_top]
    refine iSup_le fun μ ↦ ?_
    by_cases hbot : f.maxGenEigenspace μ = ⊥
    · simp [hbot]
    · by_cases hnorm : ‖μ‖ = 1
      · have hmem : μ ∈ (s_unit : Set ℂ) := (hs_unit_mem μ).mpr ⟨hbot, hnorm⟩
        exact (le_biSup f.maxGenEigenspace hmem).trans le_sup_left
      · have hmem : μ ∈ (s_strict : Set ℂ) := (hs_strict_mem μ).mpr ⟨hbot, hnorm⟩
        exact (le_biSup f.maxGenEigenspace hmem).trans le_sup_right
  have hCompl : IsCompl U_unit U_strict := ⟨h_disj_U, codisjoint_iff.mpr h_sup_U⟩
  let π_unit : (Fin n → ℂ) →ₗ[ℂ] U_unit := U_unit.projectionOnto U_strict hCompl
  let π_strict : (Fin n → ℂ) →ₗ[ℂ] U_strict := U_strict.projectionOnto U_unit hCompl.symm
  have h_decomp : ∀ v : Fin n → ℂ, (π_unit v : Fin n → ℂ) + (π_strict v : Fin n → ℂ) = v := by
    intro v
    have hsum : (π_unit v : Fin n → ℂ) + (π_strict v : Fin n → ℂ) - v ∈ U_unit ⊓ U_strict := by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · have hker : π_strict ((π_unit v : Fin n → ℂ) + (π_strict v : Fin n → ℂ) - v) = 0 := by
          rw [map_sub, map_add,
            Submodule.projectionOnto_apply_right hCompl.symm (π_unit v),
            Submodule.projectionOnto_apply_left hCompl.symm (π_strict v), zero_add, sub_self]
        exact (Submodule.projectionOnto_apply_eq_zero_iff hCompl.symm).mp hker
      · have hker : π_unit ((π_unit v : Fin n → ℂ) + (π_strict v : Fin n → ℂ) - v) = 0 := by
          rw [map_sub, map_add,
            Submodule.projectionOnto_apply_left hCompl (π_unit v),
            Submodule.projectionOnto_apply_right hCompl (π_strict v), add_zero, sub_self]
        exact (Submodule.projectionOnto_apply_eq_zero_iff hCompl).mp hker
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hsum
    exact sub_eq_zero.mp hsum
  have hU_unit_inv : ∀ w ∈ U_unit, f w ∈ U_unit :=
    fun _ hw ↦ end_mem_biSup_maxGenEigenspace_apply f s_unit hw
  have hU_strict_inv : ∀ w ∈ U_strict, f w ∈ U_strict :=
    fun _ hw ↦ end_mem_biSup_maxGenEigenspace_apply f s_strict hw
  have hπ_unit_comm : ∀ v : Fin n → ℂ, (π_unit (f v) : Fin n → ℂ) = f (π_unit v) := by
    intro v
    have h1 := congr_arg f (h_decomp v)
    rw [map_add] at h1
    have h2 := h_decomp (f v)
    have hdiff : (π_unit (f v) : Fin n → ℂ) - f (π_unit v) =
        f (π_strict v) - (π_strict (f v) : Fin n → ℂ) := by
      calc
        (π_unit (f v) : Fin n → ℂ) - f (π_unit v)
          = ((π_unit (f v) : Fin n → ℂ) + (π_strict (f v) : Fin n → ℂ)) -
              (f (π_unit v) + f (π_strict v)) +
              (f (π_strict v) - (π_strict (f v) : Fin n → ℂ)) := by abel
        _ = f (π_strict v) - (π_strict (f v) : Fin n → ℂ) := by
            rw [h2, ← h1, sub_self, zero_add]
    have hmem_inf : (π_unit (f v) : Fin n → ℂ) - f (π_unit v) ∈ U_unit ⊓ U_strict := by
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · exact U_unit.sub_mem (π_unit (f v)).2 (hU_unit_inv _ (π_unit v).2)
      · rw [hdiff]; exact U_strict.sub_mem (hU_strict_inv _ (π_strict v).2) (π_strict (f v)).2
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    exact sub_eq_zero.mp hmem_inf
  have hπ_strict_comm : ∀ v : Fin n → ℂ, (π_strict (f v) : Fin n → ℂ) = f (π_strict v) := by
    intro v
    have h1 := congr_arg f (h_decomp v)
    rw [map_add, ← hπ_unit_comm] at h1
    have h2 := h_decomp (f v)
    exact add_left_cancel (h2.trans h1.symm)
  have hCompl_mu : ∀ μ : ℂ, IsCompl (f.maxGenEigenspace μ)
      (⨆ (ν : ℂ) (_ : ν ≠ μ), f.maxGenEigenspace ν) := by
    intro μ
    refine ⟨hf_indep μ, codisjoint_iff.mpr ?_⟩
    rw [eq_top_iff, ← hf_top]
    refine iSup_le fun ν ↦ ?_
    by_cases hν : ν = μ
    · subst hν; exact le_sup_left
    · exact (le_iSup₂ (f := fun x _ ↦ f.maxGenEigenspace x) ν hν).trans le_sup_right
  let π_mu : ℂ → (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := fun μ ↦
    (f.maxGenEigenspace μ).subtype.comp
      ((f.maxGenEigenspace μ).projectionOnto _ (hCompl_mu μ))
  have hπ_mu_mem : ∀ (μ : ℂ) (v : Fin n → ℂ), π_mu μ v ∈ f.maxGenEigenspace μ :=
    fun μ v ↦ ((f.maxGenEigenspace μ).projectionOnto _ (hCompl_mu μ) v).2
  have hπ_mu_self : ∀ (μ : ℂ) (z : Fin n → ℂ), z ∈ f.maxGenEigenspace μ → π_mu μ z = z := by
    intro μ z hz
    have h1 : (f.maxGenEigenspace μ).projectionOnto _ (hCompl_mu μ) z = ⟨z, hz⟩ :=
      Submodule.projectionOnto_apply_of_mem_left (hCompl_mu μ) hz
    simp [π_mu, h1]
  have hπ_mu_other : ∀ (μ ν : ℂ) (z : Fin n → ℂ), ν ≠ μ → z ∈ f.maxGenEigenspace ν →
      π_mu μ z = 0 := by
    intro μ ν z hne hz
    have hle : f.maxGenEigenspace ν ≤ ⨆ (α : ℂ) (_ : α ≠ μ), f.maxGenEigenspace α :=
      le_iSup₂ (f := fun x _ ↦ f.maxGenEigenspace x) ν hne
    have h0 : (f.maxGenEigenspace μ).projectionOnto _ (hCompl_mu μ) z = 0 :=
      Submodule.projectionOnto_apply_of_mem_right (hCompl_mu μ) (hle hz)
    simp [π_mu, h0]
  have hπ_mu_eig : ∀ μ ∈ s_unit, ∀ v : Fin n → ℂ, f (π_mu μ v) = μ • π_mu μ v := by
    intro μ hμ v
    by_cases hw0 : π_mu μ v = 0
    · rw [hw0, map_zero, smul_zero]
    · have hnorm : ‖μ‖ = 1 := ((hs_unit_mem μ).mp hμ).2
      have hw := hπ_mu_mem μ v
      rw [Module.End.mem_maxGenEigenspace] at hw
      obtain ⟨m, hm⟩ := hw
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0; have : m = 0 := Nat.eq_zero_of_le_zero h0
        subst this; simp [hw0] at hm
      have h_ker_all : ∀ l : ℕ, 1 ≤ l →
          ((B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ l) *ᵥ (π_mu μ v) = 0 →
            (B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (π_mu μ v) = 0 := by
        intro l hl
        induction l with
        | zero => omega
        | succ l ih =>
          intro hpow
          rcases Nat.eq_zero_or_pos l with rfl | hl_pos
          · simpa using hpow
          · have h2 : ((B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2) *ᵥ
                (((B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (l - 1)) *ᵥ (π_mu μ v)) = 0 := by
              rw [Matrix.mulVec_mulVec, ← pow_add]
              have hexp : 2 + (l - 1) = l + 1 := by omega
              rwa [hexp]
            have h1 := hss μ _ hnorm h2
            rw [Matrix.mulVec_mulVec, ← pow_succ'] at h1
            have hexp : l - 1 + 1 = l := by omega
            rw [hexp] at h1
            dsimp [B_ℂ]
            exact ih (by omega) h1
      have hm_mat : ((B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ m) *ᵥ (π_mu μ v) = 0 := by
        rwa [← end_sub_smul_pow_eq_matrix B_ℂ μ m]
      have h1_mat := h_ker_all m hm_pos hm_mat
      have hBw : B_ℂ *ᵥ (π_mu μ v) = μ • π_mu μ v := sub_eq_zero.mp (by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using h1_mat)
      simpa [f, Matrix.mulVecLin_apply] using hBw
  have hπ_mu_sum : ∀ v : Fin n → ℂ, (∑ μ ∈ s_unit, π_mu μ v) = (π_unit v : Fin n → ℂ) := by
    intro v
    have h_on_strict : ∀ μ ∈ s_unit, ∀ w ∈ U_strict, π_mu μ w = 0 := by
      intro μ hμ w hw
      have hle : U_strict ≤ ⨆ (ν : ℂ) (_ : ν ≠ μ), f.maxGenEigenspace ν := by
        refine iSup₂_le fun ν hν ↦ ?_
        have hne : ν ≠ μ := by
          intro heq; subst heq
          exact ((hs_strict_mem ν).mp hν).2 ((hs_unit_mem ν).mp hμ).2
        exact le_iSup₂ (f := fun x _ ↦ f.maxGenEigenspace x) ν hne
      have h0 : (f.maxGenEigenspace μ).projectionOnto _ (hCompl_mu μ) w = 0 :=
        Submodule.projectionOnto_apply_of_mem_right (hCompl_mu μ) (hle hw)
      simp [π_mu, h0]
    have h_on_unit : ∀ w ∈ U_unit, (∑ μ ∈ s_unit, π_mu μ w) = w := by
      intro w hw
      have hsup_eq : U_unit = s_unit.sup f.maxGenEigenspace :=
        (Finset.sup_eq_iSup s_unit f.maxGenEigenspace).symm
      rw [hsup_eq] at hw
      suffices h_sub : ∀ (s : Finset ℂ) (w : Fin n → ℂ),
          w ∈ s.sup f.maxGenEigenspace →
          (∀ ν ∈ s, ∀ z ∈ f.maxGenEigenspace ν, (∑ μ ∈ s, π_mu μ z) = z) →
          (∀ ν ∈ s, ∀ z ∈ ⨆ (α : ℂ) (_ : α ≠ ν), f.maxGenEigenspace α, π_mu ν z = 0) →
          (∑ μ ∈ s, π_mu μ w) = w by
        refine h_sub s_unit w hw ?_ ?_
        · intro ν hν z hz
          rw [Finset.sum_eq_single ν]
          · exact hπ_mu_self ν z hz
          · intro μ _ hμν; exact hπ_mu_other μ ν z hμν.symm hz
          · intro hnot; exact absurd hν hnot
        · intro ν _ z hz_ne
          have h0 : (f.maxGenEigenspace ν).projectionOnto _ (hCompl_mu ν) z = 0 :=
            Submodule.projectionOnto_apply_of_mem_right (hCompl_mu ν) hz_ne
          simp [π_mu, h0]
      intro s
      induction s using Finset.induction_on with
      | empty => intro w hw _ _; simp at hw; simp [hw]
      | insert ν s hν ih =>
        intro w hw h_gen h_orth
        rw [Finset.sup_insert, Submodule.mem_sup] at hw
        obtain ⟨y, hy, z, hz, rfl⟩ := hw
        have hz_ne : z ∈ ⨆ (α : ℂ) (_ : α ≠ ν), f.maxGenEigenspace α := by
          have hle : s.sup f.maxGenEigenspace ≤ ⨆ (α : ℂ) (_ : α ≠ ν), f.maxGenEigenspace α :=
            Finset.sup_le fun α hα ↦
              le_iSup₂ (f := fun x _ ↦ f.maxGenEigenspace x) α (by rintro rfl; exact hν hα)
          exact hle hz
        have hπ_z : π_mu ν z = 0 := h_orth ν (Finset.mem_insert_self ν s) z hz_ne
        have hy_sum : (∑ μ ∈ insert ν s, π_mu μ y) = y :=
          h_gen ν (Finset.mem_insert_self ν s) y hy
        have hz_sum : (∑ μ ∈ s, π_mu μ z) = z := by
          refine ih z hz ?_ ?_
          · intro α hα u hu
            have h1 := h_gen α (Finset.mem_insert_of_mem hα) u hu
            rw [Finset.sum_insert hν] at h1
            have h0 : π_mu ν u = 0 :=
              hπ_mu_other ν α u (by rintro rfl; exact hν hα) hu
            rwa [h0, zero_add] at h1
          · intro α hα u hu_ne; exact h_orth α (Finset.mem_insert_of_mem hα) u hu_ne
        simp only [add_zero, map_add, Finset.sum_add_distrib, Finset.sum_insert hν, hπ_z, hz_sum]
        rw [← add_assoc, ← Finset.sum_insert (f := fun μ ↦ π_mu μ y) hν, hy_sum]
    conv_lhs => rw [← h_decomp v]
    simp only [map_add, Finset.sum_add_distrib]
    have h2 : ∑ μ ∈ s_unit, π_mu μ (π_strict v : Fin n → ℂ) = 0 :=
      Finset.sum_eq_zero fun μ hμ ↦ h_on_strict μ hμ _ (π_strict v).2
    rw [h_on_unit _ (π_unit v).2, h2, add_zero]
  have hπ_mu_f_unit : ∀ μ ∈ s_unit, ∀ v : Fin n → ℂ,
      π_mu μ (f (π_unit v)) = μ • π_mu μ (π_unit v) := by
    intro μ hμ v
    have hsum : (π_unit v : Fin n → ℂ) = ∑ ν ∈ s_unit, π_mu ν (π_unit v) := by
      rw [hπ_mu_sum, Submodule.projectionOnto_apply_left hCompl (π_unit v)]
    conv_lhs => rw [hsum, map_sum, map_sum]
    rw [Finset.sum_eq_single μ]
    · rw [hπ_mu_eig μ hμ, map_smul, hπ_mu_self μ _ (hπ_mu_mem μ _)]
    · intro ν hν hνμ
      rw [hπ_mu_eig ν hν, map_smul, hπ_mu_other μ ν _ hνμ (hπ_mu_mem ν _), smul_zero]
    · intro hnot; exact absurd hμ hnot
  obtain ⟨C_s, hC_s_pos, r_s, hr_s_mem, hC_s_le⟩ :=
    subspace_strict_decay B_ℂ s_strict hs_strict_lt
  have h_summable : ∀ u v : Fin n → ℂ, Summable (fun k : ℕ ↦
      Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ)))) := by
    intro u v
    have hr_nn : 0 ≤ r_s := hr_s_mem.1
    refine Summable.of_norm_bounded
      (g := fun k : ℕ ↦ ((n : ℝ) * C_s ^ 2 * ‖π_strict u‖ * ‖π_strict v‖) * (r_s ^ 2) ^ k)
      ((summable_geometric_of_lt_one (sq_nonneg r_s)
        ((sq_lt_one_iff₀ hr_nn).mpr hr_s_mem.2)).mul_left _) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have hre : |Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ)))| ≤
        ‖star ((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) ⬝ᵥ
          ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))‖ := Complex.abs_re_le_norm _
    have hdot : ‖star ((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))‖ ≤
        (n : ℝ) * (C_s * r_s ^ k * ‖π_strict u‖) * (C_s * r_s ^ k * ‖π_strict v‖) := by
      simp only [dotProduct, Pi.star_apply]
      calc
        ‖∑ i : Fin n, star (((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) i) *
            ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ)) i‖
          ≤ ∑ i : Fin n, ‖star (((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) i) *
              ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ)) i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, (C_s * r_s ^ k * ‖π_strict u‖) * (C_s * r_s ^ k * ‖π_strict v‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul ((norm_le_pi_norm _ i).trans (hC_s_le (π_strict u) k))
              ((norm_le_pi_norm _ i).trans (hC_s_le (π_strict v) k)) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * (C_s * r_s ^ k * ‖π_strict u‖) * (C_s * r_s ^ k * ‖π_strict v‖) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hpow : (n : ℝ) * (C_s * r_s ^ k * ‖π_strict u‖) * (C_s * r_s ^ k * ‖π_strict v‖) =
        ((n : ℝ) * C_s ^ 2 * ‖π_strict u‖ * ‖π_strict v‖) * (r_s ^ 2) ^ k := by
      rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
    exact hre.trans (hdot.trans_eq hpow)
  let b_tot : (Fin n → ℂ) → (Fin n → ℂ) → ℝ := fun u v ↦
    (∑ μ ∈ s_unit, Complex.re (star (π_mu μ (π_unit u : Fin n → ℂ)) ⬝ᵥ
      (π_mu μ (π_unit v : Fin n → ℂ)))) +
    ∑' k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) ⬝ᵥ
      ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ)))
  have hb_symm : ∀ u v, b_tot u v = b_tot v u := by
    intro u v
    have hre_symm : ∀ a b : Fin n → ℂ, Complex.re (star a ⬝ᵥ b) = Complex.re (star b ⬝ᵥ a) := by
      intro a b
      have hconj : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
        rw [star_dotProduct, dotProduct_comm]
        simp
      rw [← hconj, Complex.star_def, Complex.conj_re]
    dsimp [b_tot]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ ↦ hre_symm _ _
    · refine tsum_congr fun k ↦ hre_symm _ _
  have hb_add_left : ∀ u₁ u₂ v, b_tot (u₁ + u₂) v = b_tot u₁ v + b_tot u₂ v := by
    intro u₁ u₂ v
    have h1 : ∀ μ, Complex.re (star (π_mu μ (π_unit (u₁ + u₂) : Fin n → ℂ)) ⬝ᵥ
        (π_mu μ (π_unit v : Fin n → ℂ))) =
        Complex.re (star (π_mu μ (π_unit u₁ : Fin n → ℂ)) ⬝ᵥ (π_mu μ (π_unit v : Fin n → ℂ))) +
        Complex.re (star (π_mu μ (π_unit u₂ : Fin n → ℂ)) ⬝ᵥ (π_mu μ (π_unit v : Fin n → ℂ))) := by
      intro μ
      rw [map_add, Submodule.coe_add, map_add, star_add, add_dotProduct, Complex.add_re]
    have h2 : ∀ k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict (u₁ + u₂) : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))) =
        Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict u₁ : Fin n → ℂ)) ⬝ᵥ
          ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))) +
        Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict u₂ : Fin n → ℂ)) ⬝ᵥ
          ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))) := by
      intro k
      rw [map_add, Submodule.coe_add, Matrix.mulVec_add, star_add, add_dotProduct, Complex.add_re]
    dsimp [b_tot]
    simp_rw [h1, h2]
    rw [Finset.sum_add_distrib, (h_summable u₁ v).tsum_add (h_summable u₂ v)]
    ring
  have hb_smul_left : ∀ (c : ℝ) (u v : Fin n → ℂ), b_tot ((c : ℂ) • u) v = c * b_tot u v := by
    intro c u v
    have h1 : ∀ μ, Complex.re (star (π_mu μ (π_unit ((c : ℂ) • u) : Fin n → ℂ)) ⬝ᵥ
        (π_mu μ (π_unit v : Fin n → ℂ))) =
        c * Complex.re (star (π_mu μ (π_unit u : Fin n → ℂ)) ⬝ᵥ
          (π_mu μ (π_unit v : Fin n → ℂ))) := by
      intro μ
      rw [map_smul, Submodule.coe_smul, map_smul, star_smul, smul_dotProduct,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
    have h2 : ∀ k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict ((c : ℂ) • u) : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))) =
        c * Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict u : Fin n → ℂ)) ⬝ᵥ
          ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))) := by
      intro k
      rw [map_smul, Submodule.coe_smul, Matrix.mulVec_smul, star_smul, smul_dotProduct,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
    dsimp [b_tot]
    rw [mul_add]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ ↦ h1 μ
    · rw [← tsum_mul_left]; exact tsum_congr fun k ↦ h2 k
  let G : Matrix (Fin n) (Fin n) ℝ :=
    fun i j ↦ b_tot (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))
  have hG_eval : ∀ x y : Fin n → ℝ,
      x ⬝ᵥ (G *ᵥ y) = b_tot (fun i ↦ (x i : ℂ)) (fun j ↦ (y j : ℂ)) := by
    intro x y
    have hx : (fun i ↦ (x i : ℂ)) = ∑ i : Fin n, (x i : ℂ) • Pi.single i (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hy : (fun j ↦ (y j : ℂ)) = ∑ j : Fin n, (y j : ℂ) • Pi.single j (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hb_sum_left : ∀ (s : Finset (Fin n)) (u : Fin n → (Fin n → ℂ)) (v : Fin n → ℂ),
        b_tot (∑ i ∈ s, u i) v = ∑ i ∈ s, b_tot (u i) v := by
      intro s u v
      induction s using Finset.induction_on with
      | empty =>
        have h0 : b_tot 0 v = 0 := by
          have := hb_smul_left 0 0 v; simpa using this
        simp [h0]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, hb_add_left, ih, Finset.sum_insert hi]
    have hb_sum_right : ∀ (s : Finset (Fin n)) (u : Fin n → ℂ) (v : Fin n → (Fin n → ℂ)),
        b_tot u (∑ j ∈ s, v j) = ∑ j ∈ s, b_tot u (v j) := by
      intro s u v
      rw [hb_symm, hb_sum_left]
      exact Finset.sum_congr rfl fun j _ ↦ hb_symm (v j) u
    have hb_smul_right : ∀ (c : ℝ) (u v : Fin n → ℂ), b_tot u ((c : ℂ) • v) = c * b_tot u v := by
      intro c u v; rw [hb_symm, hb_smul_left, hb_symm]
    rw [hx, hy, hb_sum_left]
    simp only [hb_smul_left, hb_sum_right, hb_smul_right, dotProduct, mulVec, G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hG_symm : G.IsSymm := by
    ext i j; simp only [G]; exact hb_symm _ _
  have hG_posDef : G.PosDef := by
    refine ⟨hG_symm, fun x hx ↦ ?_⟩
    have hx_fn : (x : Fin n → ℝ) ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ congr_fun h0 i)
    have h_sum1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * G i j * xj) =
        ∑ i : Fin n, ∑ j : Fin n, star (x i) * G i j * x j := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [h_sum1]
    have h_eq_dot : (∑ i : Fin n, ∑ j : Fin n, star (x i) * G i j * x j) =
        (x : Fin n → ℝ) ⬝ᵥ (G *ᵥ (x : Fin n → ℝ)) := by
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_eq_dot, hG_eval]
    let x_ℂ : Fin n → ℂ := fun i ↦ (x i : ℂ)
    have hx_ℂ_ne : x_ℂ ≠ 0 := by
      intro h0; apply hx_fn; ext i
      have := congr_arg Complex.re (congr_fun h0 i)
      simpa [x_ℂ] using this
    have hre_nonneg : ∀ a : Fin n → ℂ, 0 ≤ Complex.re (star a ⬝ᵥ a) := by
      intro a
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hre_zero_iff : ∀ a : Fin n → ℂ, Complex.re (star a ⬝ᵥ a) = 0 ↔ a = 0 := by
      intro a
      refine ⟨fun h0 ↦ ?_, fun ha ↦ by simp [ha]⟩
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re] at h0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at h0
      ext i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
    have h1_nn : 0 ≤ ∑ μ ∈ s_unit, Complex.re (star (π_mu μ (π_unit x_ℂ : Fin n → ℂ)) ⬝ᵥ
        (π_mu μ (π_unit x_ℂ : Fin n → ℂ))) :=
      Finset.sum_nonneg fun μ _ ↦ hre_nonneg _
    have h2_nn : 0 ≤ ∑' k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict x_ℂ : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict x_ℂ : Fin n → ℂ))) :=
      tsum_nonneg fun k ↦ hre_nonneg _
    change 0 < (∑ μ ∈ s_unit, Complex.re (star (π_mu μ (π_unit x_ℂ : Fin n → ℂ)) ⬝ᵥ
      (π_mu μ (π_unit x_ℂ : Fin n → ℂ)))) +
      ∑' k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict x_ℂ : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict x_ℂ : Fin n → ℂ)))
    by_contra hle; push Not at hle
    have h1_zero : ∑ μ ∈ s_unit, Complex.re (star (π_mu μ (π_unit x_ℂ : Fin n → ℂ)) ⬝ᵥ
        (π_mu μ (π_unit x_ℂ : Fin n → ℂ))) = 0 := by linarith
    have h2_zero : ∑' k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict x_ℂ : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict x_ℂ : Fin n → ℂ))) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun μ _ ↦ hre_nonneg _)] at h1_zero
    have h_unit_zero : (π_unit x_ℂ : Fin n → ℂ) = 0 := by
      have h1 := hπ_mu_sum (π_unit x_ℂ : Fin n → ℂ)
      have h2 : π_unit (π_unit x_ℂ : Fin n → ℂ) = π_unit x_ℂ :=
        Submodule.projectionOnto_apply_of_mem_left hCompl (π_unit x_ℂ).2
      rw [h2] at h1
      rw [← h1]
      exact Finset.sum_eq_zero fun μ hμ ↦ (hre_zero_iff _).mp (h1_zero μ hμ)
    have h_k0 : Complex.re (star ((B_ℂ ^ 0) *ᵥ (π_strict x_ℂ : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ 0) *ᵥ (π_strict x_ℂ : Fin n → ℂ))) = 0 :=
      le_antisymm (((h_summable x_ℂ x_ℂ).le_tsum 0 (fun _ _ ↦ hre_nonneg _)).trans_eq h2_zero)
        (hre_nonneg _)
    simp only [pow_zero, Matrix.one_mulVec] at h_k0
    have h_strict_zero : (π_strict x_ℂ : Fin n → ℂ) = 0 := (hre_zero_iff _).mp h_k0
    apply hx_ℂ_ne
    rw [← h_decomp x_ℂ, h_unit_zero, h_strict_zero, add_zero]
  refine ⟨G, hG_posDef, fun x ↦ ?_⟩
  rw [hG_eval, hG_eval]
  have hBx_eq : (fun i ↦ ((B *ᵥ x) i : ℂ)) = f (fun i ↦ (x i : ℂ)) := by
    ext i
    simp [f, B_ℂ, mulVec, dotProduct]
  rw [hBx_eq]
  set v : Fin n → ℂ := fun i ↦ (x i : ℂ)
  have h_unit_eq : (∑ μ ∈ s_unit, Complex.re (star (π_mu μ (π_unit (f v) : Fin n → ℂ)) ⬝ᵥ
      (π_mu μ (π_unit (f v) : Fin n → ℂ)))) =
      ∑ μ ∈ s_unit, Complex.re (star (π_mu μ (π_unit v : Fin n → ℂ)) ⬝ᵥ
        (π_mu μ (π_unit v : Fin n → ℂ))) := by
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hnorm : ‖μ‖ = 1 := ((hs_unit_mem μ).mp hμ).2
    rw [hπ_unit_comm, hπ_mu_f_unit μ hμ, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, hnorm, one_pow, Complex.ofReal_one, one_mul]
  have h_strict_le : (∑' k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict (f v) : Fin n → ℂ)) ⬝ᵥ
      ((B_ℂ ^ k) *ᵥ (π_strict (f v) : Fin n → ℂ)))) ≤
      ∑' k : ℕ, Complex.re (star ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ k) *ᵥ (π_strict v : Fin n → ℂ))) := by
    have h_shift : ∀ k : ℕ, (B_ℂ ^ k) *ᵥ (π_strict (f v) : Fin n → ℂ) =
        (B_ℂ ^ (k + 1)) *ᵥ (π_strict v : Fin n → ℂ) := by
      intro k
      rw [hπ_strict_comm]
      change (B_ℂ ^ k) *ᵥ (B_ℂ *ᵥ (π_strict v : Fin n → ℂ)) = _
      rw [Matrix.mulVec_mulVec, ← pow_succ]
    simp_rw [h_shift]
    have h0_nn : 0 ≤ Complex.re (star ((B_ℂ ^ 0) *ᵥ (π_strict v : Fin n → ℂ)) ⬝ᵥ
        ((B_ℂ ^ 0) *ᵥ (π_strict v : Fin n → ℂ))) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [(h_summable v v).tsum_eq_zero_add]
    linarith
  dsimp [b_tot]
  linarith

end Papers.arxiv_2506_17990

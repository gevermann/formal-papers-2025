module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.SpectralExpansion

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Courant--Fischer Variational Spectrum for the Sturm--Liouville-Type Problem

This module proves in Lean with standard axioms the Rayleigh quotient transformation `(3.3)` and
the Courant--Fischer minimax and maximin characterizations (Remark 3.3) for the `n`-th Dirichlet
eigenvalue `λ_n` of the linear quasi-derivative Sturm--Liouville problem `(3.2)`
from `arXiv:2508.12369v2`.

## Main declarations

- `Papers.arxiv_2508_12369.integral_tildeCoeff_numerator_eq`,
  `Papers.arxiv_2508_12369.integral_tildeCoeff_denominator_eq`,
  `Papers.arxiv_2508_12369.rayleighQuotient_integratingFactor_eq`,
  `Papers.arxiv_2508_12369.nthDirichletEigenvalue_eq_minimax`,
  `Papers.arxiv_2508_12369.nthDirichletEigenvalue_zero_s_eq_minimax`,
  `Papers.arxiv_2508_12369.nthDirichletEigenvalue_zero_s_eq_maximin`,
  `Papers.arxiv_2508_12369.nthDirichletEigenvalue_eq_maximin`,
  `Papers.arxiv_2508_12369.quasiSLMinimaxValue_eq_maximin`.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3.2, equations `(3.3)`–`(3.6)` and Remark 3.3.

## Formalization notes

- None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Abstract Finite-Dimensional Courant--Fischer Lemmas -/

private lemma symBilin_zero_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v) (v : E) :
    B 0 v = 0 := by
  have h := hB_smul_left 0 0 v
  simpa using h

private lemma symBilin_sum_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    {ι : Type*} (s : Finset ι) (f : ι → E) (v : E) :
    B (∑ i ∈ s, f i) v = ∑ i ∈ s, B (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact symBilin_zero_left B hB_smul_left v
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, hB_add_left, ih, Finset.sum_insert hi]

private lemma symBilin_sum_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (u : E) {ι : Type*} (s : Finset ι) (f : ι → E) :
    B u (∑ i ∈ s, f i) = ∑ i ∈ s, B u (f i) := by
  rw [hB_comm, symBilin_sum_left B hB_add_left hB_smul_left]
  exact Finset.sum_congr rfl fun i _ ↦ hB_comm (f i) u

private lemma orthonormal_linearIndependent_symBilin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : E → E → ℝ) (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v) {ψ : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0) (m : ℕ) :
    LinearIndependent ℝ (fun j : Fin m ↦ ψ (j.1 + 1)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j₀
  have hinner : I (∑ j : Fin m, g j • ψ (j.1 + 1)) (ψ (j₀.1 + 1)) = 0 := by
    rw [hg]; exact symBilin_zero_left I hI_smul_left _
  rw [symBilin_sum_left I hI_add_left hI_smul_left] at hinner
  simp only [hI_smul_left] at hinner
  rw [Finset.sum_eq_single j₀] at hinner
  · rw [hψ_norm (j₀.1 + 1) (by omega), mul_one] at hinner; exact hinner
  · intro j _ hne
    rw [hψ_orth (j.1 + 1) (j₀.1 + 1) (by omega) (by omega) (by omega), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

private lemma rayleigh_le_of_mem_span_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1)) {ψ : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    (hψ_eig : ∀ (k : ℕ) (v : E), 1 ≤ k → B (ψ k) v = lam k * I (ψ k) v)
    {n : ℕ} (hn : 1 ≤ n) {u : E}
    (hu_mem : u ∈ Submodule.span ℝ (Set.range (fun j : Fin n ↦ ψ (j.1 + 1))))
    (hden_pos : 0 < I u u) :
    B u u / I u u ≤ lam n := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
  obtain ⟨c, rfl⟩ := hu_mem
  let S : E := ∑ j : Fin n, c j • ψ (j.1 + 1)
  have hden_eq : I S S = ∑ j : Fin n, c j ^ 2 := by
    dsimp only [S]
    rw [symBilin_sum_left I hI_add_left hI_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hI_smul_left, symBilin_sum_right I hI_comm hI_add_left hI_smul_left, Finset.sum_eq_single j]
    · rw [hI_comm, hI_smul_left, hψ_norm (j.1 + 1) (by omega)]; ring
    · intro k _ hne
      rw [hI_comm, hI_smul_left, hI_comm,
        hψ_orth (j.1 + 1) (k.1 + 1) (by omega) (by omega) (by omega), mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  have hnum_eq : B S S = ∑ j : Fin n, lam (j.1 + 1) * c j ^ 2 := by
    dsimp only [S]
    rw [symBilin_sum_left B hB_add_left hB_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_smul_left, hB_comm, symBilin_sum_left B hB_add_left hB_smul_left, Finset.sum_eq_single j]
    · rw [hB_smul_left, hψ_eig (j.1 + 1) _ (by omega), hψ_norm (j.1 + 1) (by omega)]; ring
    · intro k _ hne
      rw [hB_smul_left, hB_comm, hψ_eig (j.1 + 1) _ (by omega),
        hψ_orth (j.1 + 1) (k.1 + 1) (by omega) (by omega) (by omega), mul_zero, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  have hnum_le : B S S ≤ lam n * I S S := by
    rw [hnum_eq, hden_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlam_le : lam (j.1 + 1) ≤ lam n := by
      rcases eq_or_lt_of_le (show j.1 + 1 ≤ n by omega) with heq | hlt
      · rw [heq]
      · exact (hlam_mono (by simp) (by simp [hn]) hlt).le
    exact mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
  exact (div_le_iff₀ hden_pos).mpr hnum_le

private lemma le_rayleigh_of_orthogonal_first {E : Type*}
    (B I : E → E → ℝ) {C₀ : ℝ}
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1)) {ψ : ℕ → E}
    (hparseval : ∀ v : E, HasSum (fun m : ℕ ↦ (I (ψ (m + 1)) v) ^ 2) (I v v))
    (hbessel : ∀ (v : E) (N : ℕ),
      ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (I (ψ (m + 1)) v) ^ 2 ≤
        B v v + C₀ * I v v)
    {n : ℕ} (hn : 1 ≤ n) {u : E}
    (horth : ∀ m : ℕ, m < n - 1 → I (ψ (m + 1)) u = 0)
    (hden_pos : 0 < I u u) :
    lam n ≤ B u u / I u u := by
  have hpartial_le : ∀ N : ℕ,
      (lam n + C₀) * ∑ m ∈ Finset.range N, (I (ψ (m + 1)) u) ^ 2 ≤
        B u u + C₀ * I u u := fun N ↦ by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans (hbessel u N)
    by_cases hm : m < n - 1
    · rw [horth m hm]; simp
    · have hge : n ≤ m + 1 := by omega
      have hlam_ge : lam n ≤ lam (m + 1) := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact (hlam_mono (by simp [hn]) (by simp) hlt).le
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have htend := ((hparseval u).tendsto_sum_nat.const_mul (lam n + C₀))
  have hlim_le : (lam n + C₀) * I u u ≤ B u u + C₀ * I u u :=
    le_of_tendsto htend (Eventually.of_forall hpartial_le)
  rw [le_div_iff₀ hden_pos]
  nlinarith

private def projFirst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : E → E → ℝ) (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (ψ : ℕ → E) (m : ℕ) (S : Submodule ℝ E) : S →ₗ[ℝ] (Fin m → ℝ) where
  toFun u k := I (ψ (k.1 + 1)) u.1
  map_add' u v := by
    ext k; simp only [Submodule.coe_add, Pi.add_apply]
    calc I (ψ (k.1 + 1)) (u.1 + v.1)
        = I (u.1 + v.1) (ψ (k.1 + 1)) := hI_comm _ _
      _ = I u.1 (ψ (k.1 + 1)) + I v.1 (ψ (k.1 + 1)) := hI_add_left _ _ _
      _ = I (ψ (k.1 + 1)) u.1 + I (ψ (k.1 + 1)) v.1 :=
            congrArg₂ (· + ·) (hI_comm _ _) (hI_comm _ _)
  map_smul' c u := by
    ext k; simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    calc I (ψ (k.1 + 1)) (c • u.1)
        = I (c • u.1) (ψ (k.1 + 1)) := hI_comm _ _
      _ = c * I u.1 (ψ (k.1 + 1)) := hI_smul_left _ _ _
      _ = c * I (ψ (k.1 + 1)) u.1 := congrArg (c * ·) (hI_comm _ _)

private lemma exists_ne_zero_in_submodule_orthogonal_to_first {E : Type*} [AddCommGroup E]
    [Module ℝ E] (I : E → E → ℝ) (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    {ψ : ℕ → E} {n : ℕ} (hn : 1 ≤ n)
    {S : Submodule ℝ E} (hdim : Module.finrank ℝ S = n) :
    ∃ u ∈ S, u ≠ 0 ∧ ∀ m : ℕ, m < n - 1 → I (ψ (m + 1)) u = 0 := by
  let Φ := projFirst I hI_comm hI_add_left hI_smul_left ψ (n - 1) S
  have hker_nontriv : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hdim, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨⟨u, huS⟩, hu_ker, hu_ne⟩ := Submodule.ne_bot_iff _ |>.mp hker_nontriv
  refine ⟨u, huS, fun h0 ↦ hu_ne (Subtype.ext h0), fun m hm ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hu_ker) ⟨m, hm⟩

private def projSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (I : E → E → ℝ) (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    {m : ℕ} (v : Fin m → E) (S₀ : Submodule ℝ E) : S₀ →ₗ[ℝ] (Fin m → ℝ) where
  toFun u k := I u.1 (v k)
  map_add' u w := by
    ext k; simp only [Submodule.coe_add, Pi.add_apply]; exact hI_add_left _ _ _
  map_smul' c u := by
    ext k; simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact hI_smul_left _ _ _

private lemma exists_ne_zero_in_span_orthogonal_to_submodule {E : Type*} [AddCommGroup E]
    [Module ℝ E] (I I₀ : E → E → ℝ) (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (hI₀_comm : ∀ u v : E, I₀ u v = I₀ v u)
    (hI₀_add_left : ∀ u v w : E, I₀ (u + v) w = I₀ u w + I₀ v w)
    (hI₀_smul_left : ∀ (c : ℝ) (u v : E), I₀ (c • u) v = c * I₀ u v) {ψ : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    {n : ℕ} (hn : 1 ≤ n) {T : Submodule ℝ E}
    [FiniteDimensional ℝ T] (hdim : Module.finrank ℝ T = n - 1) :
    ∃ u ∈ Submodule.span ℝ (Set.range (fun j : Fin n ↦ ψ (j.1 + 1))),
      u ≠ 0 ∧ ∀ w ∈ T, I₀ u w = 0 := by
  obtain ⟨S₀, hS₀_eq⟩ : ∃ S₀ : Submodule ℝ E,
      S₀ = Submodule.span ℝ (Set.range (fun j : Fin n ↦ ψ (j.1 + 1))) := ⟨_, rfl⟩
  have : FiniteDimensional ℝ S₀ := hS₀_eq ▸ FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hli := orthonormal_linearIndependent_symBilin I hI_add_left hI_smul_left hψ_norm hψ_orth n
  have hS₀_dim : Module.finrank ℝ S₀ = n := by
    rw [hS₀_eq, finrank_span_eq_card hli, Fintype.card_fin]
  let bT := Module.finBasis ℝ T
  let Ψ := projSubmodule I₀ hI₀_add_left hI₀_smul_left
    (fun k : Fin (n - 1) ↦ (bT (k.cast hdim.symm)).1) S₀
  have hker_nontriv : LinearMap.ker Ψ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Ψ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hS₀_dim, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨⟨u, huS₀⟩, hu_ker, hu_ne⟩ := Submodule.ne_bot_iff _ |>.mp hker_nontriv
  refine ⟨u, hS₀_eq ▸ huS₀, fun h0 ↦ hu_ne (Subtype.ext h0), fun w hwT ↦ ?_⟩
  let wt : T := ⟨w, hwT⟩
  have hrepr := bT.sum_repr wt
  have hw_eq : w = ∑ i : Fin (Module.finrank ℝ T), bT.repr wt i • (bT i).1 := by
    have h1 : (wt : E) = ((∑ i : Fin (Module.finrank ℝ T), bT.repr wt i • bT i : T) : E) :=
      (congrArg Subtype.val hrepr).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
  rw [hw_eq, symBilin_sum_right I₀ hI₀_comm hI₀_add_left hI₀_smul_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hI₀_comm, hI₀_smul_left, hI₀_comm]
  have hi_ker := congrFun (LinearMap.mem_ker.mp hu_ker) (Fin.cast hdim i)
  have hcast : Fin.cast hdim.symm (Fin.cast hdim i) = i := by ext; rfl
  simp only [Ψ, projSubmodule, LinearMap.coe_mk, AddHom.coe_mk, hcast, Pi.zero_apply] at hi_ker
  rw [hi_ker, mul_zero]

private lemma dualRep_linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (I I₀ : E → E → ℝ)
    (hI₀_comm : ∀ u v : E, I₀ u v = I₀ v u)
    (hI₀_add_left : ∀ u v w : E, I₀ (u + v) w = I₀ u w + I₀ v w)
    (hI₀_smul_left : ∀ (c : ℝ) (u v : E), I₀ (c • u) v = c * I₀ u v)
    {ψ g : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    (hg : ∀ (m : ℕ) (u : E), I (ψ (m + 1)) u = I₀ u (g m)) (m : ℕ) :
    LinearIndependent ℝ (fun j : Fin m ↦ g j.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j₀
  have hinner : I₀ (ψ (j₀.1 + 1)) (∑ j : Fin m, c j • g j.1) = 0 := by
    rw [hc, hI₀_comm]; exact symBilin_zero_left I₀ hI₀_smul_left _
  rw [symBilin_sum_right I₀ hI₀_comm hI₀_add_left hI₀_smul_left] at hinner
  rw [Finset.sum_eq_single j₀] at hinner
  · rw [hI₀_comm, hI₀_smul_left, hI₀_comm, ← hg j₀.1 (ψ (j₀.1 + 1)),
      hψ_norm (j₀.1 + 1) (by omega), mul_one] at hinner
    exact hinner
  · intro j _ hne
    have hj_ne : j.1 + 1 ≠ j₀.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
    rw [hI₀_comm, hI₀_smul_left, hI₀_comm, ← hg j.1 (ψ (j₀.1 + 1)),
      hψ_orth (j.1 + 1) (j₀.1 + 1) (by omega) (by omega) hj_ne, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

private lemma continuous_finset_sum_fun {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : X ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma rayleigh_smul_symBilin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    {c : ℝ} (hc : c ≠ 0) (u : E) :
    B (c • u) (c • u) / I (c • u) (c • u) = B u u / I u u := by
  have hnum : B (c • u) (c • u) = c ^ 2 * B u u := by
    rw [hB_smul_left, hB_comm, hB_smul_left]; ring
  have hden : I (c • u) (c • u) = c ^ 2 * I u u := by
    rw [hI_smul_left, hI_comm, hI_smul_left]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private lemma symBilin_expand_coord {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    {m : ℕ} (v : Fin m → E) (x : Fin m → ℝ) :
    B (∑ i : Fin m, x i • v i) (∑ j : Fin m, x j • v j) =
      ∑ i : Fin m, ∑ j : Fin m, x i * (x j * B (v i) (v j)) := by
  rw [symBilin_sum_left B hB_add_left hB_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB_smul_left, symBilin_sum_right B hB_comm hB_add_left hB_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB_comm, hB_smul_left, hB_comm]

private lemma bddAbove_rayleigh_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (hden_pos : ∀ u : E, u ≠ 0 → 0 < I u u)
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] :
    BddAbove {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ B u u / I u u = r} := by
  let b := Module.finBasis ℝ S
  let m := Module.finrank ℝ S
  let φ : (Fin m → ℝ) → E := fun x ↦ ∑ i : Fin m, x i • (b i).1
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hli : LinearIndependent ℝ (fun i : Fin m ↦ (b i).1) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    exact Fintype.linearIndependent_iff.mp hli (x - y)
      (by simp only [φ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hxy, sub_self])
      |> fun h ↦ funext fun i ↦ sub_eq_zero.mp (h i)
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hnum_cont : Continuous fun x : Fin m → ℝ ↦ B (φ x) (φ x) := by
    have heq : (fun x : Fin m → ℝ ↦ B (φ x) (φ x)) = fun x : Fin m → ℝ ↦
        ∑ i : Fin m, ∑ j : Fin m, x i * (x j * B (b i).1 (b j).1) :=
      funext fun x ↦ symBilin_expand_coord B hB_comm hB_add_left hB_smul_left _ x
    rw [heq]
    exact continuous_finset_sum_fun _ _ fun i _ ↦ continuous_finset_sum_fun _ _ fun j _ ↦
      (continuous_apply i).mul ((continuous_apply j).mul continuous_const)
  have hden_cont : Continuous fun x : Fin m → ℝ ↦ I (φ x) (φ x) := by
    have heq : (fun x : Fin m → ℝ ↦ I (φ x) (φ x)) = fun x : Fin m → ℝ ↦
        ∑ i : Fin m, ∑ j : Fin m, x i * (x j * I (b i).1 (b j).1) :=
      funext fun x ↦ symBilin_expand_coord I hI_comm hI_add_left hI_smul_left _ x
    rw [heq]
    exact continuous_finset_sum_fun _ _ fun i _ ↦ continuous_finset_sum_fun _ _ fun j _ ↦
      (continuous_apply i).mul ((continuous_apply j).mul continuous_const)
  have hray_cont : ContinuousOn (fun x : Fin m → ℝ ↦ B (φ x) (φ x) / I (φ x) (φ x))
      (Metric.sphere (0 : Fin m → ℝ) 1) :=
    hnum_cont.continuousOn.div hden_cont.continuousOn fun x hx ↦
      (hden_pos (φ x) fun h0 ↦ by
        have hx0 : x = 0 := hφ_inj (h0.trans hφ_zero.symm)
        have hn1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
        rw [hx0, norm_zero] at hn1; exact zero_ne_one hn1).ne'
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).bddAbove_image hray_cont
  refine ⟨M, ?_⟩
  rintro r ⟨u, huS, hu_ne, rfl⟩
  let x : Fin m → ℝ := b.repr ⟨u, huS⟩
  have hφx : φ x = u := by
    have h1 : ((∑ i : Fin m, x i • b i : S) : E) = u := congrArg Subtype.val (b.sum_repr ⟨u, huS⟩)
    simpa only [φ, x, Submodule.coe_sum, Submodule.coe_smul] using h1
  have hx_ne : x ≠ 0 := fun h0 ↦ hu_ne (hφx ▸ h0 ▸ hφ_zero)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let y : Fin m → ℝ := ‖x‖⁻¹ • x
  have hy_mem : y ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
      inv_mul_cancel₀ hnx.ne']
  have hφy : φ y = ‖x‖⁻¹ • u := by
    rw [← hφx]
    simp only [φ, y, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [← (rayleigh_smul_symBilin B I hB_comm hB_smul_left hI_comm hI_smul_left
    (inv_ne_zero hnx.ne') u), ← hφy]
  exact hM ⟨y, hy_mem, rfl⟩

private lemma exists_ne_zero_of_finrank_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Submodule ℝ E} (hpos : 0 < Module.finrank ℝ S) :
    ∃ u ∈ S, u ≠ 0 := by
  have hbot : S ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  exact (Submodule.ne_bot_iff S).mp hbot

private lemma abstract_spectral_minimax {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (hden_pos : ∀ u : E, u ≠ 0 → 0 < I u u)
    {C₀ C₁ : ℝ} (hcoerc₁ : ∀ u : E, 0 ≤ B u u + C₁ * I u u)
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1)) {ψ : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    (hψ_eig : ∀ (k : ℕ) (v : E), 1 ≤ k → B (ψ k) v = lam k * I (ψ k) v)
    (hparseval : ∀ v : E, HasSum (fun m : ℕ ↦ (I (ψ (m + 1)) v) ^ 2) (I v v))
    (hbessel : ∀ (v : E) (N : ℕ),
      ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (I (ψ (m + 1)) v) ^ 2 ≤
        B v v + C₀ * I v v)
    {n : ℕ} (hn : 1 ≤ n) :
    lam n = sInf {m : ℝ | ∃ S : Submodule ℝ E,
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n ∧
        sSup {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ B u u / I u u = r} = m} := by
  have hray_ge_negC₁ : ∀ w : E, w ≠ 0 → -C₁ ≤ B w w / I w w := fun w hw ↦ by
    rw [le_div_iff₀ (hden_pos w hw)]
    have h0 := hcoerc₁ w
    linarith
  have hψ_ne : ∀ k : ℕ, 1 ≤ k → ψ k ≠ 0 := fun k hk h0 ↦ by
    have hd := hψ_norm k hk
    rw [h0, symBilin_zero_left I hI_smul_left] at hd
    exact zero_ne_one hd
  have hψ_ray : ∀ k : ℕ, 1 ≤ k → B (ψ k) (ψ k) / I (ψ k) (ψ k) = lam k :=
    fun k hk ↦ by rw [hψ_eig k (ψ k) hk, hψ_norm k hk, mul_one, div_one]
  let S₀ := Submodule.span ℝ (Set.range (fun j : Fin n ↦ ψ (j.1 + 1)))
  have hS₀_fin : FiniteDimensional ℝ S₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hS₀_dim : Module.finrank ℝ S₀ = n := by
    rw [finrank_span_eq_card
      (orthonormal_linearIndependent_symBilin I hI_add_left hI_smul_left hψ_norm hψ_orth n),
      Fintype.card_fin]
  have hψn_mem_S₀ : ψ n ∈ S₀ := by
    have hmem : ψ ((n - 1) + 1) ∈ S₀ := Submodule.subset_span ⟨⟨n - 1, by omega⟩, rfl⟩
    rwa [Nat.sub_add_cancel hn] at hmem
  have hS₀_sup : sSup {r : ℝ | ∃ u ∈ S₀, u ≠ 0 ∧ B u u / I u u = r} = lam n := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨lam n, ψ n, hψn_mem_S₀, hψ_ne n hn, hψ_ray n hn⟩ ?_ fun w hw ↦
      ⟨lam n, ⟨ψ n, hψn_mem_S₀, hψ_ne n hn, hψ_ray n hn⟩, hw⟩
    rintro r ⟨u, huS₀, hu_ne, rfl⟩
    exact rayleigh_le_of_mem_span_first B I hB_comm hB_add_left hB_smul_left
      hI_comm hI_add_left hI_smul_left hlam_mono hψ_norm hψ_orth
      hψ_eig hn huS₀ (hden_pos u hu_ne)
  let Outer := {m : ℝ | ∃ S : Submodule ℝ E,
    FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n ∧
      sSup {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ B u u / I u u = r} = m}
  have hS₀_in : lam n ∈ Outer := ⟨S₀, hS₀_fin, hS₀_dim, hS₀_sup⟩
  have hOuter_bdd : BddBelow Outer := by
    refine ⟨-C₁, ?_⟩
    rintro m ⟨S, hfin, hdim, rfl⟩
    obtain ⟨u, huS, hu_ne⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ S)
    exact (hray_ge_negC₁ u hu_ne).trans
      (le_csSup (bddAbove_rayleigh_submodule B I hB_comm hB_add_left hB_smul_left
        hI_comm hI_add_left hI_smul_left hden_pos S) ⟨u, huS, hu_ne, rfl⟩)
  refine le_antisymm (le_csInf ⟨lam n, hS₀_in⟩ ?_) (csInf_le hOuter_bdd hS₀_in)
  rintro m ⟨S, hfin, hdim, rfl⟩
  obtain ⟨u, huS, hu_ne, horth⟩ :=
    exists_ne_zero_in_submodule_orthogonal_to_first I hI_comm hI_add_left hI_smul_left
      (ψ := ψ) hn hdim
  exact (le_rayleigh_of_orthogonal_first B I hlam_mono hparseval hbessel hn horth
    (hden_pos u hu_ne)).trans
    (le_csSup (bddAbove_rayleigh_submodule B I hB_comm hB_add_left hB_smul_left
      hI_comm hI_add_left hI_smul_left hden_pos S) ⟨u, huS, hu_ne, rfl⟩)

private lemma abstract_spectral_maximin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I I₀ : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (hI₀_comm : ∀ u v : E, I₀ u v = I₀ v u)
    (hI₀_add_left : ∀ u v w : E, I₀ (u + v) w = I₀ u w + I₀ v w)
    (hI₀_smul_left : ∀ (c : ℝ) (u v : E), I₀ (c • u) v = c * I₀ u v)
    (hden_pos : ∀ u : E, u ≠ 0 → 0 < I u u)
    {C₀ C₁ : ℝ} (hcoerc₁ : ∀ u : E, 0 ≤ B u u + C₁ * I u u)
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1)) {ψ g : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    (hψ_eig : ∀ (k : ℕ) (v : E), 1 ≤ k → B (ψ k) v = lam k * I (ψ k) v)
    (hg : ∀ (m : ℕ) (u : E), I (ψ (m + 1)) u = I₀ u (g m))
    (hparseval : ∀ v : E, HasSum (fun m : ℕ ↦ (I (ψ (m + 1)) v) ^ 2) (I v v))
    (hbessel : ∀ (v : E) (N : ℕ),
      ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (I (ψ (m + 1)) v) ^ 2 ≤
        B v v + C₀ * I v v)
    {n : ℕ} (hn : 1 ≤ n) :
    lam n = sSup {m : ℝ | ∃ T : Submodule ℝ E,
      FiniteDimensional ℝ T ∧ Module.finrank ℝ T = n - 1 ∧
        sInf {r : ℝ | ∃ u : E,
          (∀ w ∈ T, I₀ u w = 0) ∧ u ≠ 0 ∧ B u u / I u u = r} = m} := by
  have hray_ge_negC₁ : ∀ w : E, w ≠ 0 → -C₁ ≤ B w w / I w w := fun w hw ↦ by
    rw [le_div_iff₀ (hden_pos w hw)]
    have h0 := hcoerc₁ w
    linarith
  have hψ_ne : ∀ k : ℕ, 1 ≤ k → ψ k ≠ 0 := fun k hk h0 ↦ by
    have hd := hψ_norm k hk
    rw [h0, symBilin_zero_left I hI_smul_left] at hd
    exact zero_ne_one hd
  have hψ_ray : ∀ k : ℕ, 1 ≤ k → B (ψ k) (ψ k) / I (ψ k) (ψ k) = lam k :=
    fun k hk ↦ by rw [hψ_eig k (ψ k) hk, hψ_norm k hk, mul_one, div_one]
  let T₀ := Submodule.span ℝ (Set.range (fun j : Fin (n - 1) ↦ g j.1))
  have hT₀_fin : FiniteDimensional ℝ T₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hT₀_dim : Module.finrank ℝ T₀ = n - 1 := by
    rw [finrank_span_eq_card
      (dualRep_linearIndependent I I₀ hI₀_comm hI₀_add_left hI₀_smul_left
        hψ_norm hψ_orth hg (n - 1)),
      Fintype.card_fin]
  have hψn_orth_T₀ : ∀ w ∈ T₀, I₀ (ψ n) w = 0 := by
    intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [symBilin_sum_right I₀ hI₀_comm hI₀_add_left hI₀_smul_left]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hI₀_comm, hI₀_smul_left, hI₀_comm, ← hg j.1 (ψ n),
      hI_comm (ψ (j.1 + 1)) (ψ n), hψ_orth n (j.1 + 1) hn (by omega) (by omega), mul_zero]
  have hT₀_inf : sInf {r : ℝ | ∃ u : E,
      (∀ w ∈ T₀, I₀ u w = 0) ∧ u ≠ 0 ∧ B u u / I u u = r} = lam n := by
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨lam n, ψ n, hψn_orth_T₀, hψ_ne n hn, hψ_ray n hn⟩ ?_ fun w hw ↦
      ⟨lam n, ⟨ψ n, hψn_orth_T₀, hψ_ne n hn, hψ_ray n hn⟩, hw⟩
    rintro r ⟨u, horthT₀, hu_ne, rfl⟩
    refine le_rayleigh_of_orthogonal_first B I hlam_mono hparseval hbessel hn
      (fun m hm ↦ ?_) (hden_pos u hu_ne)
    have hmem : g m ∈ T₀ := Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    exact (hg m u).trans (horthT₀ (g m) hmem)
  let Outer := {m : ℝ | ∃ T : Submodule ℝ E,
    FiniteDimensional ℝ T ∧ Module.finrank ℝ T = n - 1 ∧
      sInf {r : ℝ | ∃ u : E,
        (∀ w ∈ T, I₀ u w = 0) ∧ u ≠ 0 ∧ B u u / I u u = r} = m}
  have hT₀_in : lam n ∈ Outer := ⟨T₀, hT₀_fin, hT₀_dim, hT₀_inf⟩
  have hOuter_spec : ∀ m ∈ Outer, m ≤ lam n := by
    rintro m ⟨T, hfin, hdim, rfl⟩
    obtain ⟨u, huS₀, hu_ne, horthT⟩ :=
      exists_ne_zero_in_span_orthogonal_to_submodule I I₀ hI_add_left hI_smul_left
        hI₀_comm hI₀_add_left hI₀_smul_left hψ_norm hψ_orth hn hdim
    have hbelow : BddBelow {r : ℝ | ∃ u : E,
        (∀ w ∈ T, I₀ u w = 0) ∧ u ≠ 0 ∧ B u u / I u u = r} := by
      refine ⟨-C₁, ?_⟩
      rintro r ⟨v, _, hv_ne, rfl⟩
      exact hray_ge_negC₁ v hv_ne
    exact (csInf_le hbelow ⟨u, horthT, hu_ne, rfl⟩).trans
      (rayleigh_le_of_mem_span_first B I hB_comm hB_add_left hB_smul_left
        hI_comm hI_add_left hI_smul_left hlam_mono hψ_norm hψ_orth
        hψ_eig hn huS₀ (hden_pos u hu_ne))
  exact le_antisymm (le_csSup ⟨lam n, hOuter_spec⟩ hT₀_in) (csSup_le ⟨lam n, hT₀_in⟩ hOuter_spec)

/-! ### 2. Courant--Fischer Minimax and Maximin Characterizations (Remark 3.3) -/

private lemma abstract_spectral_minimax_ext {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (hden_pos : ∀ u : E, u ≠ 0 → 0 < I u u)
    {C₀ C₁ : ℝ} (hcoerc₁ : ∀ u : E, 0 ≤ B u u + C₁ * I u u)
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1)) {ψ : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    (hψ_eig : ∀ (k : ℕ) (v : E), 1 ≤ k → B (ψ k) v = lam k * I (ψ k) v)
    (hparseval : ∀ v : E, HasSum (fun m : ℕ ↦ (I (ψ (m + 1)) v) ^ 2) (I v v))
    (hbessel : ∀ (v : E) (N : ℕ),
      ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (I (ψ (m + 1)) v) ^ 2 ≤
        B v v + C₀ * I v v)
    {n : ℕ} (hn : 1 ≤ n)
    (R : E → ℝ) (hR : ∀ u : E, B u u / I u u = R u) :
    lam n = sInf {m : ℝ | ∃ S : Submodule ℝ E,
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S = n ∧
        sSup {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ R u = r} = m} := by
  refine (abstract_spectral_minimax B I hB_comm hB_add_left hB_smul_left
    hI_comm hI_add_left hI_smul_left hden_pos hcoerc₁ hlam_mono
    hψ_norm hψ_orth hψ_eig hparseval hbessel hn).trans ?_
  have hS : ∀ S : Submodule ℝ E,
      {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ B u u / I u u = r} =
        {r : ℝ | ∃ u ∈ S, u ≠ 0 ∧ R u = r} := fun S ↦ Set.ext fun _ ↦
    ⟨fun ⟨u, hu, hne, hr⟩ ↦ ⟨u, hu, hne, (hR u).symm.trans hr⟩,
     fun ⟨u, hu, hne, hr⟩ ↦ ⟨u, hu, hne, (hR u).trans hr⟩⟩
  refine congr_arg sInf (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, hfin, hdim, hm⟩; exact ⟨S, hfin, hdim, (congr_arg sSup (hS S)).symm.trans hm⟩
  · rintro ⟨S, hfin, hdim, hm⟩; exact ⟨S, hfin, hdim, (congr_arg sSup (hS S)).trans hm⟩

private lemma abstract_spectral_maximin_ext {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B I I₀ : E → E → ℝ) (hB_comm : ∀ u v : E, B u v = B v u)
    (hB_add_left : ∀ u v w : E, B (u + v) w = B u w + B v w)
    (hB_smul_left : ∀ (c : ℝ) (u v : E), B (c • u) v = c * B u v)
    (hI_comm : ∀ u v : E, I u v = I v u)
    (hI_add_left : ∀ u v w : E, I (u + v) w = I u w + I v w)
    (hI_smul_left : ∀ (c : ℝ) (u v : E), I (c • u) v = c * I u v)
    (hI₀_comm : ∀ u v : E, I₀ u v = I₀ v u)
    (hI₀_add_left : ∀ u v w : E, I₀ (u + v) w = I₀ u w + I₀ v w)
    (hI₀_smul_left : ∀ (c : ℝ) (u v : E), I₀ (c • u) v = c * I₀ u v)
    (hden_pos : ∀ u : E, u ≠ 0 → 0 < I u u)
    {C₀ C₁ : ℝ} (hcoerc₁ : ∀ u : E, 0 ≤ B u u + C₁ * I u u)
    {lam : ℕ → ℝ} (hlam_mono : StrictMonoOn lam (Ici 1)) {ψ g : ℕ → E}
    (hψ_norm : ∀ k : ℕ, 1 ≤ k → I (ψ k) (ψ k) = 1)
    (hψ_orth : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → I (ψ j) (ψ k) = 0)
    (hψ_eig : ∀ (k : ℕ) (v : E), 1 ≤ k → B (ψ k) v = lam k * I (ψ k) v)
    (hg : ∀ (m : ℕ) (u : E), I (ψ (m + 1)) u = I₀ u (g m))
    (hparseval : ∀ v : E, HasSum (fun m : ℕ ↦ (I (ψ (m + 1)) v) ^ 2) (I v v))
    (hbessel : ∀ (v : E) (N : ℕ),
      ∑ m ∈ Finset.range N, (lam (m + 1) + C₀) * (I (ψ (m + 1)) v) ^ 2 ≤
        B v v + C₀ * I v v)
    {n : ℕ} (hn : 1 ≤ n)
    (P : Submodule ℝ E → E → Prop)
    (hP : ∀ (T : Submodule ℝ E) (u : E), P T u ↔ ∀ w ∈ T, I₀ u w = 0)
    (R : E → ℝ) (hR : ∀ u : E, B u u / I u u = R u) :
    lam n = sSup {m : ℝ | ∃ T : Submodule ℝ E,
      FiniteDimensional ℝ T ∧ Module.finrank ℝ T = n - 1 ∧
        sInf {r : ℝ | ∃ u : E, P T u ∧ u ≠ 0 ∧ R u = r} = m} := by
  refine (abstract_spectral_maximin B I I₀ hB_comm hB_add_left hB_smul_left
    hI_comm hI_add_left hI_smul_left hI₀_comm hI₀_add_left hI₀_smul_left
    hden_pos hcoerc₁ hlam_mono hψ_norm hψ_orth hψ_eig hg hparseval hbessel hn).trans ?_
  have hT : ∀ T : Submodule ℝ E,
      {r : ℝ | ∃ u : E, (∀ w ∈ T, I₀ u w = 0) ∧ u ≠ 0 ∧ B u u / I u u = r} =
        {r : ℝ | ∃ u : E, P T u ∧ u ≠ 0 ∧ R u = r} := fun T ↦ Set.ext fun _ ↦
    ⟨fun ⟨u, ho, hne, hr⟩ ↦
      ⟨u, (hP T u).mpr ho, hne, (hR u).symm.trans hr⟩,
     fun ⟨u, ho, hne, hr⟩ ↦
      ⟨u, (hP T u).mp ho, hne, (hR u).trans hr⟩⟩
  refine congr_arg sSup (Set.ext fun m ↦ ⟨?_, ?_⟩)
  · rintro ⟨T, hfin, hdim, hm⟩; exact ⟨T, hfin, hdim, (congr_arg sInf (hT T)).symm.trans hm⟩
  · rintro ⟨T, hfin, hdim, hm⟩; exact ⟨T, hfin, hdim, (congr_arg sInf (hT T)).trans hm⟩

private lemma vsQuot_intervalDomain_eq (p Q ω : ℝ → ℝ) (a b : ℝ)
    (u : W1p0 volume (intervalDomain a b) 2) :
    quasiSLBilin p Q a b u u / quasiSLInner ω a b u u =
      quasiSLRayleighQuotient p Q ω a b u := by
  rw [quasiSLBilin_self, quasiSLInner_self, quasiSLRayleighQuotient_apply]

private lemma selfAdjoint_spectral_minimax {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p 0 Q ω a b hab hp hp_pos continuousOn_const hQ hω hω_pos n =
      quasiSLMinimaxValue p Q ω a b n := by
  have hΩ : ∀ x ∈ intervalDomain a b, x 0 ∈ Ioo a b := fun _ hx ↦ mem_intervalDomain.1 hx
  let lam := nthDirichletEigenvalue p 0 Q ω a b hab hp hp_pos continuousOn_const hQ hω hω_pos
  have hlam_mono : StrictMonoOn lam (Ici 1) := fun _ hm _ hn' hmn ↦
    nthDirichletEigenvalue_strictMono hab hp hp_pos continuousOn_const hQ hω hω_pos hm hmn
  have hlam_eig : ∀ k : ℕ, 1 ≤ k → IsQuasiSLDirichletEigenvalue p 0 Q ω a b (lam k) :=
    fun _ hk ↦ isQuasiSLDirichletEigenvalue_nthDirichletEigenvalue hab hp hp_pos continuousOn_const
      hQ hω hω_pos hk
  have hlam_surj : ∀ μ : ℝ,
      IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k :=
    fun _ hμ ↦ (isQuasiSLDirichletEigenvalue_iff_exists_nthDirichletEigenvalue hab hp hp_pos
      continuousOn_const hQ hω hω_pos).mp hμ
  obtain ⟨ψ, _, _, hψ_norm, hψ_orth, hψ_eig, hparseval, hbessel⟩ :=
    exists_quasiSL_spectral_expansion_on hab (rfl : intervalDomain a b = intervalDomain a b)
      hp hp_pos hQ hω hω_pos hlam_mono hlam_eig hlam_surj
  obtain ⟨C₁, c₀, _, _, hc₀_pos, _, hb_coerc₁⟩ :=
    exists_shift_bounds_on hab hΩ hp hp_pos hQ hω hω_pos
  have hnorm_nn : ∀ u : W1p0 volume (intervalDomain a b) 2, 0 ≤ vsW1p0Norm u := fun u ↦ by
    rw [vsW1p0Norm_eq]; exact norm_nonneg _
  rw [quasiSLMinimaxValue_def]
  exact abstract_spectral_minimax_ext
    (quasiSLBilin p Q a b) (quasiSLInner ω a b)
    (quasiSLBilin_comm p Q a b)
    (fun u v w ↦ by
      simpa only [vsBilinOn_intervalDomain] using vsBilinOn_add_left hab hΩ hp hQ u v w)
    (fun c u v ↦ by
      simpa only [vsBilinOn_intervalDomain] using vsBilinOn_smul_left p Q c u v)
    (quasiSLInner_comm ω a b)
    (fun u v w ↦ by
      simpa only [vsInnerOn_intervalDomain] using vsInnerOn_add_left hab hΩ hω u v w)
    (fun c u v ↦ by
      simpa only [vsInnerOn_intervalDomain] using vsInnerOn_smul_left ω c u v)
    (fun u hu ↦ by rw [quasiSLInner_self]; exact quasiSLDenominator_pos hab hω hω_pos hu)
    (fun u ↦ by
      have h0 : 0 ≤ quasiSLBilin p Q a b u u + C₁ * quasiSLInner ω a b u u := by
        simpa only [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] using
          (mul_nonneg (mul_nonneg hc₀_pos.le (hnorm_nn u)) (hnorm_nn u)).trans (hb_coerc₁ u)
      exact h0)
    hlam_mono
    (fun k hk ↦ by simpa only [vsInnerOn_intervalDomain] using hψ_norm k hk)
    (fun j k hj hk hne ↦ by simpa only [vsInnerOn_intervalDomain] using hψ_orth j k hj hk hne)
    (fun k v hk ↦ by
      simpa only [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] using hψ_eig k v hk)
    (fun v ↦ by simpa only [vsInnerOn_intervalDomain] using hparseval v)
    (fun v N ↦ by
      simpa only [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] using hbessel v N)
    hn
    (quasiSLRayleighQuotient p Q ω a b)
    (vsQuot_intervalDomain_eq p Q ω a b)

private lemma vsMemLp_weight_mul_lp {ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hω : ContinuousOn ω (Icc a b))
    (f : Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) 2
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) := by
  let μ := volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hω.norm
  have hC0 : 0 ≤ ‖ω xmax‖ := norm_nonneg _
  have hω_asm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0)) μ :=
    ((hω.mono Ioo_subset_Icc_self).comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0).continuousOn
      fun _ hx ↦ mem_intervalDomain.1 hx).aestronglyMeasurable
      (intervalDomain a b).isOpen.measurableSet
  have hasm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ω (x 0) * f x) μ :=
    hω_asm.mul (Lp.aestronglyMeasurable f)
  have hω_bdd : ∀ᵐ x ∂μ, ‖ω (x 0)‖ ≤ ‖ω xmax‖ := by
    filter_upwards [ae_restrict_mem (intervalDomain a b).isOpen.measurableSet] with x hx
    exact hxmax (Ioo_subset_Icc_self (mem_intervalDomain.1 hx))
  have hle : eLpNorm (fun x ↦ ω (x 0) * f x) 2 μ ≤ ‖‖ω xmax‖‖ₑ * eLpNorm f 2 μ := by
    calc eLpNorm (fun x ↦ ω (x 0) * f x) 2 μ
        ≤ eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖ω xmax‖ • f x) 2 μ := by
          refine eLpNorm_mono_ae hasm ?_
          filter_upwards [hω_bdd] with x hx
          rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hx) (abs_nonneg _)
      _ ≤ ‖‖ω xmax‖‖ₑ * eLpNorm f 2 μ :=
          eLpNorm_const_smul_le (c := ‖ω xmax‖) (f := (f : EuclideanSpace ℝ (Fin 1) → ℝ))
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp f))

private lemma selfAdjoint_spectral_maximin {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p 0 Q ω a b hab hp hp_pos continuousOn_const hQ hω hω_pos n =
      quasiSLMaximinValue p Q ω a b n := by
  have hΩ : ∀ x ∈ intervalDomain a b, x 0 ∈ Ioo a b := fun _ hx ↦ mem_intervalDomain.1 hx
  let lam := nthDirichletEigenvalue p 0 Q ω a b hab hp hp_pos continuousOn_const hQ hω hω_pos
  have hlam_mono : StrictMonoOn lam (Ici 1) := fun _ hm _ hn' hmn ↦
    nthDirichletEigenvalue_strictMono hab hp hp_pos continuousOn_const hQ hω hω_pos hm hmn
  have hlam_eig : ∀ k : ℕ, 1 ≤ k → IsQuasiSLDirichletEigenvalue p 0 Q ω a b (lam k) :=
    fun _ hk ↦ isQuasiSLDirichletEigenvalue_nthDirichletEigenvalue hab hp hp_pos continuousOn_const
      hQ hω hω_pos hk
  have hlam_surj : ∀ μ : ℝ,
      IsQuasiSLDirichletEigenvalue p 0 Q ω a b μ → ∃ k : ℕ, 1 ≤ k ∧ μ = lam k :=
    fun _ hμ ↦ (isQuasiSLDirichletEigenvalue_iff_exists_nthDirichletEigenvalue hab hp hp_pos
      continuousOn_const hQ hω hω_pos).mp hμ
  obtain ⟨ψ, _, _, hψ_norm, hψ_orth, hψ_eig, hparseval, hbessel⟩ :=
    exists_quasiSL_spectral_expansion_on hab (rfl : intervalDomain a b = intervalDomain a b)
      hp hp_pos hQ hω hω_pos hlam_mono hlam_eig hlam_surj
  obtain ⟨C₁, c₀, _, _, hc₀_pos, _, hb_coerc₁⟩ :=
    exists_shift_bounds_on hab hΩ hp hp_pos hQ hω hω_pos
  have hnorm_nn : ∀ u : W1p0 volume (intervalDomain a b) 2, 0 ≤ vsW1p0Norm u := fun u ↦ by
    rw [vsW1p0Norm_eq]; exact norm_nonneg _
  let E := W1p0 volume (intervalDomain a b) 2
  let val := W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)
  let hrep : ∀ m : ℕ, MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ω (x 0) * W1p.value (ψ (m + 1) : W1p volume (intervalDomain a b) 2) x) 2
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun m ↦ vsMemLp_weight_mul_lp hab hω _
  let g : ℕ → E := fun m ↦
    (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ ((hrep m).toLp _)).comp val)
  have hg : ∀ (m : ℕ) (u : E), quasiSLInner ω a b (ψ (m + 1)) u = ⟪u, g m⟫_ℝ := fun m u ↦ by
    rw [real_inner_comm]
    dsimp only [g]
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p0.valueL_apply, MeasureTheory.L2.inner_def (E := ℝ),
      quasiSLInner_apply]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hrep m)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
    ring
  rw [quasiSLMaximinValue_def]
  exact abstract_spectral_maximin_ext
    (quasiSLBilin p Q a b) (quasiSLInner ω a b) (fun u w : E ↦ ⟪u, w⟫_ℝ)
    (quasiSLBilin_comm p Q a b)
    (fun u v w ↦ by
      simpa only [vsBilinOn_intervalDomain] using vsBilinOn_add_left hab hΩ hp hQ u v w)
    (fun c u v ↦ by
      simpa only [vsBilinOn_intervalDomain] using vsBilinOn_smul_left p Q c u v)
    (quasiSLInner_comm ω a b)
    (fun u v w ↦ by
      simpa only [vsInnerOn_intervalDomain] using vsInnerOn_add_left hab hΩ hω u v w)
    (fun c u v ↦ by
      simpa only [vsInnerOn_intervalDomain] using vsInnerOn_smul_left ω c u v)
    (fun u w ↦ real_inner_comm w u)
    (fun u v w ↦ inner_add_left u v w)
    (fun c u w ↦ real_inner_smul_left u w c)
    (fun u hu ↦ by rw [quasiSLInner_self]; exact quasiSLDenominator_pos hab hω hω_pos hu)
    (fun u ↦ by
      have h0 : 0 ≤ quasiSLBilin p Q a b u u + C₁ * quasiSLInner ω a b u u := by
        simpa only [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] using
          (mul_nonneg (mul_nonneg hc₀_pos.le (hnorm_nn u)) (hnorm_nn u)).trans (hb_coerc₁ u)
      exact h0)
    hlam_mono
    (fun k hk ↦ by simpa only [vsInnerOn_intervalDomain] using hψ_norm k hk)
    (fun j k hj hk hne ↦ by simpa only [vsInnerOn_intervalDomain] using hψ_orth j k hj hk hne)
    (fun k v hk ↦ by
      simpa only [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] using hψ_eig k v hk)
    hg
    (fun v ↦ by simpa only [vsInnerOn_intervalDomain] using hparseval v)
    (fun v N ↦ by
      simpa only [vsBilinOn_intervalDomain, vsInnerOn_intervalDomain] using hbessel v N)
    hn
    (fun T u ↦ u ∈ Tᗮ)
    (fun T u ↦ (Submodule.mem_orthogonal T u).trans (forall₂_congr fun w _ ↦ by
      rw [real_inner_comm]))
    (quasiSLRayleighQuotient p Q ω a b)
    (vsQuot_intervalDomain_eq p Q ω a b)

/-! ### 3. Rayleigh Quotient Transformation and Non-Self-Adjoint Spectrum (`(3.3)`–`(3.6)`) -/

/-- Numerator transformation under the integrating-factor substitution
`v(x) = exp(∫_a^x s(t) dt) y(x)`:
`∫_a^b (p(x)(y'(x) + s(x)y(x))^2 + q(x)y(x)^2) dx = ∫_a^b (p̃(x)(v'(x))^2 + Q(x)v(x)^2) dx`. -/
theorem integral_tildeCoeff_numerator_eq {p s q y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hy : DifferentiableOn ℝ y (Icc a b)) :
    let v : ℝ → ℝ := fun x ↦ integratingFactor s a x * y x
    ∫ x in a..b, (p x * (derivWithin y (Icc a b) x + s x * y x) ^ 2 + q x * y x ^ 2) =
      ∫ x in a..b,
        (tildeCoeff s p a x * (derivWithin v (Icc a b) x) ^ 2 + tildeCoeff s q a x * v x ^ 2) := by
  intro v
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab.le] at hx
  obtain ⟨hy_eq, hqd_eq⟩ := quasiDerivWithin_mul_integratingFactor hab hs hy hx
  rw [quasiDerivWithin_apply] at hqd_eq
  rw [hqd_eq, hy_eq, tildeCoeff_eq_mul_integratingFactor_inv_sq,
    tildeCoeff_eq_mul_integratingFactor_inv_sq]
  ring

/-- Denominator transformation under the integrating-factor substitution
`v(x) = exp(∫_a^x s(t) dt) y(x)`:
`∫_a^b ω(x) y(x)^2 dx = ∫_a^b ω̃(x) v(x)^2 dx`. -/
theorem integral_tildeCoeff_denominator_eq {s ω y : ℝ → ℝ} {a b : ℝ} :
    let v : ℝ → ℝ := fun x ↦ integratingFactor s a x * y x
    ∫ x in a..b, ω x * y x ^ 2 = ∫ x in a..b, tildeCoeff s ω a x * v x ^ 2 := by
  intro v
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [tildeCoeff_eq_mul_integratingFactor_inv_sq]
  have hmul : (integratingFactor s a x)⁻¹ * integratingFactor s a x = 1 :=
    inv_mul_cancel₀ (integratingFactor_ne_zero s a x)
  dsimp only [v]
  calc ω x * y x ^ 2
      = ω x * ((integratingFactor s a x)⁻¹ * integratingFactor s a x) ^ 2 * y x ^ 2 := by
          rw [hmul, one_pow, mul_one]
    _ = ω x * (integratingFactor s a x)⁻¹ ^ 2 * (integratingFactor s a x * y x) ^ 2 := by ring

/-- Rayleigh quotient transformation under the
integrating-factor substitution `v(x) = exp(∫_a^x s(t) dt) y(x)` on `[a, b]`. -/
theorem rayleighQuotient_integratingFactor_eq {p s q ω y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    let v : ℝ → ℝ := fun x ↦ integratingFactor s a x * y x
    (∫ x in a..b, (p x * (derivWithin y (Icc a b) x + s x * y x) ^ 2 + q x * y x ^ 2)) /
        (∫ x in a..b, ω x * y x ^ 2) =
      (∫ x in a..b,
          (tildeCoeff s p a x * (derivWithin v (Icc a b) x) ^ 2 + tildeCoeff s q a x * v x ^ 2)) /
        (∫ x in a..b, tildeCoeff s ω a x * v x ^ 2) := by
  intro v
  rw [integral_tildeCoeff_numerator_eq hab hs (hy.differentiableOn one_ne_zero),
    integral_tildeCoeff_denominator_eq]

/-- **Courant--Fischer minimax characterization**: for `n ≥ 1`, the `n`-th Dirichlet eigenvalue
`λ_n` of the linear quasi-derivative Sturm--Liouville problem equals
`quasiSLMinimaxValue (tildeCoeff s p a) (tildeCoeff s q a) (tildeCoeff s ω a) a b n`. -/
theorem nthDirichletEigenvalue_eq_minimax {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n =
      quasiSLMinimaxValue (tildeCoeff s p a) (tildeCoeff s q a) (tildeCoeff s ω a) a b n :=
  (nthDirichletEigenvalue_eq_tilde_selfAdjoint hab hp hp_pos hs hq hω hω_pos hn).trans
    (selfAdjoint_spectral_minimax hab (continuousOn_tildeCoeff hab.le hs hp)
      (fun x hx ↦ tildeCoeff_pos (hp_pos x hx)) (continuousOn_tildeCoeff hab.le hs hq)
      (continuousOn_tildeCoeff hab.le hs hω) (fun x hx ↦ tildeCoeff_pos (hω_pos x hx)) hn)

/-- **Courant--Fischer minimax characterization for self-adjoint (`s = 0`) problems**: requires only
`ContinuousOn p (Icc a b)` and `ContinuousOn Q (Icc a b)`. -/
theorem nthDirichletEigenvalue_zero_s_eq_minimax {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p 0 Q ω a b hab hp hp_pos continuousOn_const hQ hω hω_pos n =
      quasiSLMinimaxValue p Q ω a b n :=
  selfAdjoint_spectral_minimax hab hp hp_pos hQ hω hω_pos hn

/-- **Courant--Fischer maximin characterization for self-adjoint (`s = 0`) problems**: requires only
`ContinuousOn p (Icc a b)` and `ContinuousOn Q (Icc a b)`. -/
theorem nthDirichletEigenvalue_zero_s_eq_maximin {p Q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hQ : ContinuousOn Q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p 0 Q ω a b hab hp hp_pos continuousOn_const hQ hω hω_pos n =
      quasiSLMaximinValue p Q ω a b n :=
  selfAdjoint_spectral_maximin hab hp hp_pos hQ hω hω_pos hn

/-- **Courant--Fischer maximin characterization**: for `n ≥ 1`, the `n`-th Dirichlet eigenvalue
`λ_n` of the linear quasi-derivative Sturm--Liouville problem equals
`quasiSLMaximinValue (tildeCoeff s p a) (tildeCoeff s q a) (tildeCoeff s ω a) a b n`. -/
theorem nthDirichletEigenvalue_eq_maximin {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n =
      quasiSLMaximinValue (tildeCoeff s p a) (tildeCoeff s q a) (tildeCoeff s ω a) a b n :=
  (nthDirichletEigenvalue_eq_tilde_selfAdjoint hab hp hp_pos hs hq hω hω_pos hn).trans
    (selfAdjoint_spectral_maximin hab (continuousOn_tildeCoeff hab.le hs hp)
      (fun x hx ↦ tildeCoeff_pos (hp_pos x hx)) (continuousOn_tildeCoeff hab.le hs hq)
      (continuousOn_tildeCoeff hab.le hs hω) (fun x hx ↦ tildeCoeff_pos (hω_pos x hx)) hn)

/-- **Minimax-maximin duality**: for `n ≥ 1`, `quasiSLMinimaxValue` and `quasiSLMaximinValue`
coincide for the exponentially rescaled self-adjoint Sturm--Liouville problem. -/
theorem quasiSLMinimaxValue_eq_maximin {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    quasiSLMinimaxValue (tildeCoeff s p a) (tildeCoeff s q a) (tildeCoeff s ω a) a b n =
      quasiSLMaximinValue (tildeCoeff s p a) (tildeCoeff s q a) (tildeCoeff s ω a) a b n :=
  (nthDirichletEigenvalue_eq_minimax hab hp hp_pos hs hq hω hω_pos hn).symm.trans
    (nthDirichletEigenvalue_eq_maximin hab hp hp_pos hs hq hω hω_pos hn)

end Papers.arxiv_2508_12369

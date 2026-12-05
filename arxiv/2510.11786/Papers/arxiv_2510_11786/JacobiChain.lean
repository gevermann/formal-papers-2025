module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Krylov Polynomials and
   Quantum Query Complexity", arXiv:2510.11786, https://arxiv.org/abs/2510.11786. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Hermitian
public import Papers.arxiv_2510_11786.Lanczos
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Krylov Dimension, Hilbert Basis, Jacobi Matrix, Krylov Chain ODE, and Continued Fractions

This module continues Section 2 of Kiran Adhikari, *Krylov Polynomials and Quantum Query
Complexity* (`arXiv:2510.11786`), covering:

* Krylov dimension `krylovDim H ψ₀ : ℕ∞` (`main.tex:210`), finite-dimensional `H`-invariance,
  and the orthonormal `HilbertBasis` of `krylovClosure H ψ₀`,
* Favard measure uniqueness for bounded self-adjoint `H` (`main.tex:324-330`),
* the Hermitian tridiagonal Krylov (Jacobi) matrix `J` (`main.tex:230-240`),
* Krylov chain amplitudes `ψ_n(t)`, the tight-binding ODE (`main.tex:248`), and mean position
  `C(t)` (`main.tex:252`),
* the exact Schur-complement continued fraction identity for `((z I - J)⁻¹)_{0,0}`
  (`main.tex:308-312`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Polynomial
open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2510_11786


section KrylovDimensionAndBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Krylov dimension `m = dim 𝒦(H, |ψ₀⟩) ∈ ℕ∞` (`main.tex:210`), defined as the first index
where the Lanczos vector vanishes (or `⊤` if it never vanishes). -/
def krylovDim (H : E →L[ℂ] E) (ψ₀ : E) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ krylovVec H ψ₀ n = 0 }

/-- `n < krylovDim H ψ₀` iff the `n`-th Krylov vector is nonzero. -/
theorem lt_krylovDim_iff (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    (n : ℕ∞) < krylovDim H ψ₀ ↔ krylovVec H ψ₀ n ≠ 0 := by
  unfold krylovDim
  constructor
  · intro hlt hzero
    have hle : sInf { d : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = d ∧ krylovVec H ψ₀ k = 0 } ≤ (n : ℕ∞) :=
      csInf_le (OrderBot.bddBelow _) ⟨n, rfl, hzero⟩
    exact not_lt_of_ge hle hlt
  · intro hne
    by_contra hle
    push Not at hle
    -- If `sInf S ≤ n`, then `S` contains some `k ≤ n`, contradicting `krylovVec n ≠ 0`.
    have hneS : ({ d : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = d ∧ krylovVec H ψ₀ k = 0 }).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sInf_empty] at hle
      exact (ENat.natCast_lt_top n).not_ge hle
    have hmem : sInf { d : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = d ∧ krylovVec H ψ₀ k = 0 } ∈
        { d : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = d ∧ krylovVec H ψ₀ k = 0 } :=
      csInf_mem hneS
    rcases hmem with ⟨k, hk_eq, hk0⟩
    have hkn : k ≤ n := by
      rw [← hk_eq] at hle
      exact Nat.cast_le.mp hle
    exact hne (krylovVec_eq_zero_of_le H ψ₀ hk0 hkn)

/-- Characterization of finite Krylov dimension `krylovDim H ψ₀ = m`. -/
theorem krylovDim_eq_nat_iff (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) :
    krylovDim H ψ₀ = m ↔ (∀ k < m, krylovVec H ψ₀ k ≠ 0) ∧ krylovVec H ψ₀ m = 0 := by
  constructor
  · intro hm
    refine ⟨fun k hk ↦ (lt_krylovDim_iff H ψ₀ k).mp (hm ▸ Nat.cast_lt.mpr hk), ?_⟩
    by_contra hne
    have hlt := (lt_krylovDim_iff H ψ₀ m).mpr hne
    rw [hm] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hpos, hzero⟩
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) ⟨m, rfl, hzero⟩
    · refine le_csInf ⟨(m : ℕ∞), m, rfl, hzero⟩ ?_
      rintro _ ⟨k, rfl, hk0⟩
      by_contra hlt
      push Not at hlt
      exact hpos k (Nat.cast_lt.mp hlt) hk0

/-- For a nonzero initial state `‖ψ₀‖ = 1`, `0 < krylovDim H ψ₀`. -/
theorem krylovDim_pos (H : E →L[ℂ] E) {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) : 0 < krylovDim H ψ₀ := by
  have hne : krylovVec H ψ₀ 0 ≠ 0 := by
    intro h0
    have : ‖ψ₀‖ = 0 := by simpa using congrArg norm h0
    linarith
  exact (lt_krylovDim_iff H ψ₀ 0).mpr hne

/-- When `krylovDim H ψ₀ = m`, all off-diagonal Lanczos coefficients `b_1, ..., b_{m-1}` are
strictly positive and `b_m = 0`. -/
theorem lanczosB_pos_of_lt_krylovDim (H : E →L[ℂ] E) (ψ₀ : E) {k : ℕ}
    (hk0 : 0 < k) (hk : (k : ℕ∞) < krylovDim H ψ₀) : 0 < lanczosB H ψ₀ k := by
  cases k with
  | zero => omega
  | succ r =>
    have hne : krylovVec H ψ₀ (r + 1) ≠ 0 := (lt_krylovDim_iff H ψ₀ (r + 1)).mp hk
    have hbne : lanczosB H ψ₀ (r + 1) ≠ 0 := mt (krylovVec_succ_eq_zero_iff H ψ₀ r).mpr hne
    exact lt_of_le_of_ne (lanczosB_nonneg H ψ₀ (r + 1)) (Ne.symm hbne)

/-- When `krylovDim H ψ₀ = m`, `krylovSubspace H ψ₀ m` is `H`-invariant. -/
theorem apply_mem_krylovSubspace_of_krylovDim_eq (H : E →L[ℂ] E) (ψ₀ : E) {m : ℕ}
    (hm : krylovDim H ψ₀ = m) {x : E} (hx : x ∈ krylovSubspace H ψ₀ m) :
    H x ∈ krylovSubspace H ψ₀ m := by
  rw [← span_krylovVec_eq_krylovSubspace H ψ₀ m] at hx ⊢
  have hKm0 : krylovVec H ψ₀ m = 0 := ((krylovDim_eq_nat_iff H ψ₀ m).mp hm).2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    rw [lanczos_recurrence H ψ₀ i.1]
    have hm1 : krylovVec H ψ₀ i.1 ∈
        Submodule.span ℂ (Set.range fun j : Fin m ↦ krylovVec H ψ₀ j) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hm2 : krylovVec H ψ₀ (i.1 + 1) ∈
        Submodule.span ℂ (Set.range fun j : Fin m ↦ krylovVec H ψ₀ j) := by
      by_cases hi1 : i.1 + 1 < m
      · exact Submodule.subset_span ⟨⟨i.1 + 1, hi1⟩, rfl⟩
      · have heq : i.1 + 1 = m := by omega
        rw [heq, hKm0]
        exact Submodule.zero_mem _
    have hm3 : lanczosPrev H ψ₀ i.1 ∈
        Submodule.span ℂ (Set.range fun j : Fin m ↦ krylovVec H ψ₀ j) := by
      cases hi0 : i.1 with
      | zero => simp
      | succ p => exact Submodule.subset_span ⟨⟨p, by omega⟩, by simp⟩
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hm1) (Submodule.smul_mem _ _ hm2))
      (Submodule.smul_mem _ _ hm3)
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- When `krylovDim H ψ₀ = m`, `krylovClosure H ψ₀ = krylovSubspace H ψ₀ m`. -/
theorem krylovClosure_eq_krylovSubspace_of_krylovDim_eq (H : E →L[ℂ] E) (ψ₀ : E) {m : ℕ}
    (hm : krylovDim H ψ₀ = m) : krylovClosure H ψ₀ = krylovSubspace H ψ₀ m := by
  have hspan_le : krylovSpan H ψ₀ ≤ krylovSubspace H ψ₀ m := by
    rw [krylovSpan_le_iff]
    intro k
    induction k with
    | zero =>
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : ψ₀ = 0 := by
          simpa [krylovVec_zero] using ((krylovDim_eq_nat_iff H ψ₀ 0).mp hm).2
        simp [h0]
      · rw [← span_krylovVec_eq_krylovSubspace]
        exact Submodule.subset_span ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, by simp⟩
    | succ r ih =>
      have hpow : (H ^ (r + 1)) ψ₀ = H ((H ^ r) ψ₀) := by rw [pow_succ']; rfl
      rw [hpow]
      exact apply_mem_krylovSubspace_of_krylovDim_eq H ψ₀ hm ih
  exact le_antisymm
    (krylovClosure_le_of_isClosed H ψ₀ (krylovSubspace H ψ₀ m).isClosed_of_finiteDimensional
      hspan_le)
    ((krylovSubspace_le_krylovSpan H ψ₀ m).trans (krylovSpan_le_krylovClosure H ψ₀))

/-- Active Krylov index type `{ n : ℕ // (n : ℕ∞) < krylovDim H ψ₀ }`. -/
abbrev KrylovIdx (H : E →L[ℂ] E) (ψ₀ : E) : Type :=
  { n : ℕ // (n : ℕ∞) < krylovDim H ψ₀ }

/-- Every Krylov vector lies in `krylovClosure H ψ₀`. -/
theorem krylovVec_mem_krylovClosure (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) :
    krylovVec H ψ₀ n ∈ krylovClosure H ψ₀ := by
  have hmem : krylovVec H ψ₀ n ∈ krylovSubspace H ψ₀ (n + 1) := by
    rw [← span_krylovVec_eq_krylovSubspace]
    exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
  exact krylovSpan_le_krylovClosure H ψ₀ (krylovSubspace_le_krylovSpan H ψ₀ (n + 1) hmem)

/-- The active Krylov vectors `{|K_n⟩ : n < krylovDim}` form an orthonormal `HilbertBasis` of the
closed Krylov subspace `krylovClosure H ψ₀` (uniformly in both finite and infinite dimensions). -/
def krylovHilbertBasis [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) :
    HilbertBasis (KrylovIdx H ψ₀) ℂ (krylovClosure H ψ₀) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun i : KrylovIdx H ψ₀ ↦ ⟨krylovVec H ψ₀ i.1, krylovVec_mem_krylovClosure H ψ₀ i.1⟩)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : krylovVec H ψ₀ i.1 ≠ 0 := (lt_krylovDim_iff H ψ₀ i.1).mp i.2
      change ⟪krylovVec H ψ₀ i.1, krylovVec H ψ₀ j.1⟫_ℂ = if i = j then 1 else 0
      rw [inner_krylovVec_eq_ite hH hψ hi]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [hij, hne])
    (by
      rw [Submodule.eq_bot_iff]
      rintro ⟨x, hx⟩ hx_orth
      apply Subtype.ext
      -- `x` is orthogonal to every active `K_n`, hence to every `K_n`, hence to `krylovSpan`,
      -- hence to `krylovClosure`, so `⟪x, x⟫ = 0`.
      have horth_all : ∀ n : ℕ, ⟪krylovVec H ψ₀ n, x⟫_ℂ = 0 := by
        intro n
        by_cases hn : (n : ℕ∞) < krylovDim H ψ₀
        · have hmem : (⟨krylovVec H ψ₀ n, krylovVec_mem_krylovClosure H ψ₀ n⟩ :
              krylovClosure H ψ₀) ∈ Submodule.span ℂ (Set.range fun i : KrylovIdx H ψ₀ ↦
                (⟨krylovVec H ψ₀ i.1, krylovVec_mem_krylovClosure H ψ₀ i.1⟩ :
                  krylovClosure H ψ₀)) :=
            Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
          exact hx_orth _ hmem
        · have h0 : krylovVec H ψ₀ n = 0 := by
            by_contra hne
            exact hn ((lt_krylovDim_iff H ψ₀ n).mpr hne)
          simp [h0]
      let S : Submodule ℂ E :=
        { carrier := {y : E | ⟪y, x⟫_ℂ = 0}
          add_mem' := fun {u v} hu hv ↦ by
            change ⟪u + v, x⟫_ℂ = 0
            rw [inner_add_left, hu, hv, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {u} hu ↦ by
            change ⟪c • u, x⟫_ℂ = 0
            rw [inner_smul_left, hu, mul_zero] }
      have hspan_le : krylovSpan H ψ₀ ≤ S := by
        rw [krylovSpan_le_iff]
        intro k
        have hk_mem : (H ^ k) ψ₀ ∈ Submodule.span ℂ
            (Set.range fun j : Fin (k + 1) ↦ krylovVec H ψ₀ j) := by
          rw [span_krylovVec_eq_krylovSubspace]
          have hmem := aeval_apply_mem_krylovSubspace H ψ₀ (p := Polynomial.X ^ k) (d := k)
            (by simp)
          simpa using hmem
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hk_mem
        · rintro _ ⟨j, rfl⟩; exact horth_all j.1
        · exact S.zero_mem
        · intro u v _ _ hu hv; exact S.add_mem hu hv
        · intro c u _ hu; exact S.smul_mem c hu
      have hcl : IsClosed (S : Set E) :=
        isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
      have hxx : ⟪x, x⟫_ℂ = 0 := krylovClosure_le_of_isClosed H ψ₀ hcl hspan_le hx
      exact inner_self_eq_zero.mp hxx)

@[simp]
theorem krylovHilbertBasis_apply [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (i : KrylovIdx H ψ₀) :
    ((krylovHilbertBasis hH hψ i : krylovClosure H ψ₀) : E) = krylovVec H ψ₀ i.1 := by
  simp [krylovHilbertBasis]

/-- When `krylovDim H ψ₀ = m`, `Module.finrank ℂ (krylovClosure H ψ₀) = m`. -/
theorem finrank_krylovClosure_of_krylovDim_eq [CompleteSpace E] {H : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) :
    Module.finrank ℂ (krylovClosure H ψ₀) = m := by
  have hsub := krylovClosure_eq_krylovSubspace_of_krylovDim_eq H ψ₀ hm
  have _ : FiniteDimensional ℂ (krylovClosure H ψ₀) := by rw [hsub]; infer_instance
  have hli : LinearIndependent ℂ (fun i : Fin m ↦
      (⟨krylovVec H ψ₀ i.1, krylovVec_mem_krylovClosure H ψ₀ i.1⟩ : krylovClosure H ψ₀)) := by
    have horth : Orthonormal ℂ (fun i : Fin m ↦
        (⟨krylovVec H ψ₀ i.1, krylovVec_mem_krylovClosure H ψ₀ i.1⟩ : krylovClosure H ψ₀)) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : krylovVec H ψ₀ i.1 ≠ 0 := (lt_krylovDim_iff H ψ₀ i.1).mp (hm ▸ Nat.cast_lt.mpr i.2)
      change ⟪krylovVec H ψ₀ i.1, krylovVec H ψ₀ j.1⟫_ℂ = if i = j then 1 else 0
      rw [inner_krylovVec_eq_ite hH hψ hi]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Fin.val_ne_of_ne hij]
    exact horth.linearIndependent
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin m ↦
      (⟨krylovVec H ψ₀ i.1, krylovVec_mem_krylovClosure H ψ₀ i.1⟩ : krylovClosure H ψ₀)) := by
    intro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ krylovVec H ψ₀ i) := by
      rw [span_krylovVec_eq_krylovSubspace, ← hsub]
      exact hx
    have hmem : ∀ y (hy : y ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ krylovVec H ψ₀ i)),
        (⟨y, hsub.symm ▸ (span_krylovVec_eq_krylovSubspace H ψ₀ m ▸ hy)⟩ : krylovClosure H ψ₀) ∈
          Submodule.span ℂ (Set.range fun i : Fin m ↦
            (⟨krylovVec H ψ₀ i.1, krylovVec_mem_krylovClosure H ψ₀ i.1⟩ : krylovClosure H ψ₀)) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; exact Submodule.smul_mem _ c hu
    exact hmem x hx'
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).trans (Fintype.card_fin m)

/-- Favard measure uniqueness (`main.tex:324-330`): any finite measure `ν` on `ℝ` supported on
`spectrum ℝ H` that makes the active Favard polynomials orthonormal (which in particular forces
total mass `1` via `P_0 = 1`) and, in the finite Krylov case `krylovDim = m`, annihilates the
degree-`m` termination residual polynomial `favardResidualPoly H ψ₀ (m - 1)` must equal
`spectralMeasure H hH ψ₀`. -/
theorem eq_spectralMeasure_of_favard_ortho [CompleteSpace E] {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν_supp : ν (spectrum ℝ H)ᶜ = 0)
    (hν_ortho : ∀ j k : ℕ, (j : ℕ∞) < krylovDim H ψ₀ → (k : ℕ∞) < krylovDim H ψ₀ →
      ∫ x : ℝ, (favardPoly H ψ₀ j).eval x * (favardPoly H ψ₀ k).eval x ∂ν =
        if j = k then 1 else 0)
    (hν_term : ∀ m : ℕ, 0 < m → krylovDim H ψ₀ = m →
      ∫ x : ℝ, ((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2 ∂ν = 0) :
    ν = spectralMeasure H hH ψ₀ := by
  refine eq_spectralMeasure_of_moments H hH ψ₀ ν hν_supp fun k ↦ ?_
  -- Express `X^k` modulo `favardResidualPoly` (when finite) as a real linear combination of active
  -- Favard polynomials `P_0, ..., P_r`.
  have hcomp : IsCompact (spectrum ℝ H) :=
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) H
  have hint_poly : ∀ p : ℝ[X], Integrable (fun x : ℝ ↦ p.eval x) ν := by
    intro p
    obtain ⟨M, -, hM⟩ := (specCutSymbol H hH (fun x : ℝ ↦ ((p.eval x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp p.continuous).continuousOn).exists_bound
    refine Integrable.of_bound p.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_iff.mpr hν_supp] with x hx
    have hMx := hM x
    rw [specCutSymbol_apply_of_mem _ _ _ _ hx, Complex.norm_real] at hMx
    exact hMx
  -- Helper: any polynomial `q : ℝ[X]` can be decomposed as `q = ∑_{j < n} c_j P_j` (+ multiple of
  -- `favardResidualPoly H ψ₀ (m - 1)` when `krylovDim = m`).
  have hdecomp : ∀ q : ℝ[X], ∃ (N : ℕ) (c : ℕ → ℝ) (s : ℝ[X]),
      (∀ j < N, (j : ℕ∞) < krylovDim H ψ₀) ∧
      (∀ x : ℝ, q.eval x =
        (∑ j ∈ Finset.range N, c j * (favardPoly H ψ₀ j).eval x) +
          match krylovDim H ψ₀ with
          | ⊤ => 0
          | (m : ℕ) => s.eval x * (favardResidualPoly H ψ₀ (m - 1)).eval x) := by
    intro q
    -- First reduce `q` modulo `Q_m` if `krylovDim = m` (finite).
    cases hdim : krylovDim H ψ₀ with
    | top =>
      -- Every polynomial of degree `≤ d` is a linear combination of `P_0, ..., P_d`.
      suffices hspan : ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree ≤ d →
          ∃ c : ℕ → ℝ, p = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * favardPoly H ψ₀ j by
        obtain ⟨c, hc⟩ := hspan q.natDegree q le_rfl
        refine ⟨q.natDegree + 1, c, 0, fun j _ ↦ ENat.natCast_lt_top j, fun x ↦ ?_⟩
        conv_lhs => rw [hc]
        simp [Polynomial.eval_finsetSum]
        rfl
      intro d
      induction d with
      | zero =>
        intro p hp
        refine ⟨fun _ ↦ p.coeff 0, ?_⟩
        rw [Finset.sum_range_one, favardPoly_zero, mul_one]
        exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
      | succ d ih =>
        intro p hp
        have hd1_ne : krylovVec H ψ₀ (d + 1) ≠ 0 :=
          (lt_krylovDim_iff H ψ₀ (d + 1)).mp (hdim ▸ ENat.natCast_lt_top _)
        obtain ⟨hdeg_P, hlc_P⟩ := favardPoly_degree_and_leadingCoeff H ψ₀ hd1_ne
        let α : ℝ := p.coeff (d + 1) / (favardPoly H ψ₀ (d + 1)).leadingCoeff
        let r : ℝ[X] := p - Polynomial.C α * favardPoly H ψ₀ (d + 1)
        have hr_deg : r.natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
          have hj_ge : d + 1 ≤ j := hj
          rcases eq_or_lt_of_le hj_ge with rfl | hgt
          · simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, α]
            have hcoeff : (favardPoly H ψ₀ (d + 1)).coeff (d + 1) =
                (favardPoly H ψ₀ (d + 1)).leadingCoeff := by
              simpa [hdeg_P] using Polynomial.coeff_natDegree (p := favardPoly H ψ₀ (d + 1))
            rw [hcoeff, div_mul_cancel₀ _ hlc_P.ne', sub_self]
          · have hp0 : p.coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)
            have hP0 : (favardPoly H ψ₀ (d + 1)).coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [r, hp0, hP0]
        obtain ⟨c, hc⟩ := ih r hr_deg
        refine ⟨fun j ↦ if j = d + 1 then α else c j, ?_⟩
        rw [Finset.sum_range_succ]
        have hsum : ∑ j ∈ Finset.range (d + 1),
            Polynomial.C (if j = d + 1 then α else c j) * favardPoly H ψ₀ j = r := by
          rw [hc]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
          simp [hjne]
        rw [hsum]
        simp [r]
    | coe m =>
      have hm_pos : 0 < m := by
        have hpos := krylovDim_pos H hψ
        rw [hdim] at hpos
        exact Nat.cast_pos.mp hpos
      have hm1_ne : krylovVec H ψ₀ (m - 1) ≠ 0 :=
        (lt_krylovDim_iff H ψ₀ (m - 1)).mp (hdim ▸ Nat.cast_lt.mpr (Nat.sub_lt hm_pos zero_lt_one))
      obtain ⟨hQ_deg, hQ_lc⟩ := favardResidualPoly_degree_and_leadingCoeff H ψ₀ hm1_ne
      have hQ_ne : favardResidualPoly H ψ₀ (m - 1) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.leadingCoeff_zero] at hQ_lc; exact lt_irrefl 0 hQ_lc
      let Q := favardResidualPoly H ψ₀ (m - 1)
      let sE := q / Q
      let rE := q % Q
      have hqrE : q = rE + Q * sE := by
        rw [add_comm]
        exact (EuclideanDomain.div_add_mod q Q).symm
      have hrE_deg : rE.natDegree < m := by
        by_cases hr0 : rE = 0
        · rw [hr0, Polynomial.natDegree_zero]; exact hm_pos
        · have hlt := Polynomial.degree_mod_lt q hQ_ne
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hQ_ne, hQ_deg,
            Nat.sub_add_cancel hm_pos] at hlt
          exact Nat.cast_lt.mp hlt
      -- Express `rE` (of degree `< m`) as a linear combination of `P_0, ..., P_{m-1}`.
      suffices hspan : ∀ d : ℕ, d < m → ∀ p : ℝ[X], p.natDegree ≤ d →
          ∃ c : ℕ → ℝ, p = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * favardPoly H ψ₀ j by
        obtain ⟨c, hc⟩ := hspan (m - 1) (Nat.sub_lt hm_pos zero_lt_one) rE (by omega)
        refine ⟨m, c, sE, fun j hj ↦ Nat.cast_lt.mpr hj, fun x ↦ ?_⟩
        have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        rw [hqrE, hc, hm_eq]
        simp [Polynomial.eval_finsetSum, Q, mul_comm]
      intro d
      induction d with
      | zero =>
        intro _ p hp
        refine ⟨fun _ ↦ p.coeff 0, ?_⟩
        rw [Finset.sum_range_one, favardPoly_zero, mul_one]
        exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
      | succ d ih =>
        intro hd1 p hp
        have hd1_ne : krylovVec H ψ₀ (d + 1) ≠ 0 :=
          (lt_krylovDim_iff H ψ₀ (d + 1)).mp (hdim ▸ Nat.cast_lt.mpr hd1)
        obtain ⟨hdeg_P, hlc_P⟩ := favardPoly_degree_and_leadingCoeff H ψ₀ hd1_ne
        let α : ℝ := p.coeff (d + 1) / (favardPoly H ψ₀ (d + 1)).leadingCoeff
        let r : ℝ[X] := p - Polynomial.C α * favardPoly H ψ₀ (d + 1)
        have hr_deg : r.natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
          have hj_ge : d + 1 ≤ j := hj
          rcases eq_or_lt_of_le hj_ge with rfl | hgt
          · simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, α]
            have hcoeff : (favardPoly H ψ₀ (d + 1)).coeff (d + 1) =
                (favardPoly H ψ₀ (d + 1)).leadingCoeff := by
              simpa [hdeg_P] using Polynomial.coeff_natDegree (p := favardPoly H ψ₀ (d + 1))
            rw [hcoeff, div_mul_cancel₀ _ hlc_P.ne', sub_self]
          · have hp0 : p.coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)
            have hP0 : (favardPoly H ψ₀ (d + 1)).coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [r, hp0, hP0]
        obtain ⟨c, hc⟩ := ih (Nat.lt_of_succ_lt hd1) r hr_deg
        refine ⟨fun j ↦ if j = d + 1 then α else c j, ?_⟩
        rw [Finset.sum_range_succ]
        have hsum : ∑ j ∈ Finset.range (d + 1),
            Polynomial.C (if j = d + 1 then α else c j) * favardPoly H ψ₀ j = r := by
          rw [hc]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
        rw [hsum]
        simp [r]
  -- Apply `hdecomp` to `Polynomial.X ^ k` and integrate against both `ν` and `spectralMeasure H hH
  -- ψ₀`.
  obtain ⟨N, c, s, hN, heval⟩ := hdecomp (Polynomial.X ^ k)
  -- Show the residual term integrates to `0` under BOTH `ν` and `spectralMeasure H hH ψ₀`.
  have hQ_ae_zero : ∀ (μ' : Measure ℝ) [IsFiniteMeasure μ'],
      μ' (spectrum ℝ H)ᶜ = 0 →
      (∀ m : ℕ, 0 < m → krylovDim H ψ₀ = m →
        ∫ x : ℝ, ((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2 ∂μ' = 0) →
      ∀ᵐ x ∂μ',
        (match krylovDim H ψ₀ with
          | ⊤ => (0 : ℝ)
          | (m : ℕ) => s.eval x * (favardResidualPoly H ψ₀ (m - 1)).eval x) = 0 := by
    intro μ' _ hμ'_supp hμ'_term
    cases hdim : krylovDim H ψ₀ with
    | top => exact ae_of_all _ fun _ ↦ rfl
    | coe m =>
      have hm_pos : 0 < m := by
        have hpos := krylovDim_pos H hψ
        rw [hdim] at hpos
        exact Nat.cast_pos.mp hpos
      have h0 := hμ'_term m hm_pos hdim
      have hint_sq : Integrable (fun x : ℝ ↦ ((favardResidualPoly H ψ₀ (m -
        1)).eval x) ^ 2) μ' := by
        obtain ⟨M, -, hM⟩ := (specCutSymbol H hH
          (fun x : ℝ ↦ ((((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2 : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp ((favardResidualPoly H ψ₀ (m -
            1)).continuous.pow 2)).continuousOn).exists_bound
        refine Integrable.of_bound
          ((favardResidualPoly H ψ₀ (m - 1)).continuous.pow 2).aestronglyMeasurable M ?_
        filter_upwards [ae_iff.mpr hμ'_supp] with x hx
        have hMx := hM x
        rw [specCutSymbol_apply_of_mem _ _ _ _ hx, Complex.norm_real] at hMx
        exact hMx
      have hae_sq : (fun x : ℝ ↦ ((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2) =ᵐ[μ'] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint_sq).mp h0
      filter_upwards [hae_sq] with x hx
      have hQx : (favardResidualPoly H ψ₀ (m - 1)).eval x = 0 := sq_eq_zero_iff.mp hx
      simp [hQx]
  have hμ_term : ∀ m : ℕ, 0 < m → krylovDim H ψ₀ = m →
      ∫ x : ℝ, ((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2 ∂(spectralMeasure H hH ψ₀) = 0 := by
    intro m hm_pos hdim
    have hKm0 : krylovVec H ψ₀ m = 0 := ((krylovDim_eq_nat_iff H ψ₀ m).mp hdim).2
    have hbm0 : lanczosB H ψ₀ m = 0 := lanczosB_eq_zero_of_krylovVec_eq_zero H ψ₀ hKm0
    have hres0 : lanczosResidual H ψ₀ (m - 1) = 0 := by
      have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
      have : ‖lanczosResidual H ψ₀ (m - 1)‖ = 0 := by
        rw [← lanczosB_succ, hm_eq, hbm0]
      exact norm_eq_zero.mp this
    have hnorm := norm_sq_aeval_apply H hH
      ((favardResidualPoly H ψ₀ (m - 1)).map (algebraMap ℝ ℂ)) ψ₀
    rw [aeval_favardResidualPoly_apply, hres0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hcast : ∫ x : ℝ, ‖((favardResidualPoly H ψ₀ (m -
      1)).map (algebraMap ℝ ℂ)).eval (x : ℂ)‖ ^ 2
        ∂(spectralMeasure H hH ψ₀) =
        ∫ x : ℝ, ((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2 ∂(spectralMeasure H hH ψ₀) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hev : ((favardResidualPoly H ψ₀ (m - 1)).map (algebraMap ℝ ℂ)).eval (x : ℂ) =
          (((favardResidualPoly H ψ₀ (m - 1)).eval x : ℝ) : ℂ) := by
        simpa using Polynomial.eval_map_apply (f := algebraMap ℝ ℂ)
          (p := favardResidualPoly H ψ₀ (m - 1)) x
      dsimp only
      rw [hev, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hcast, ← hnorm]
  -- Evaluate the real integral of `x^k` under any measure satisfying the hypotheses: it equals `c
  -- 0`
  -- (if `0 < N`, else `0`), because `∫ P_j = ∫ P_0 * P_j = δ_{0, j}`!
  have hint_eq : ∀ (μ' : Measure ℝ) [IsFiniteMeasure μ'],
      μ' (spectrum ℝ H)ᶜ = 0 →
      (∀ j k' : ℕ, (j : ℕ∞) < krylovDim H ψ₀ → (k' : ℕ∞) < krylovDim H ψ₀ →
        ∫ x : ℝ, (favardPoly H ψ₀ j).eval x * (favardPoly H ψ₀ k').eval x ∂μ' =
          if j = k' then 1 else 0) →
      (∀ m : ℕ, 0 < m → krylovDim H ψ₀ = m →
        ∫ x : ℝ, ((favardResidualPoly H ψ₀ (m - 1)).eval x) ^ 2 ∂μ' = 0) →
      ∫ x : ℝ, x ^ k ∂μ' = ∑ j ∈ Finset.range N, c j * (if 0 = j then 1 else 0) := by
    intro μ' _ hμ'_supp hμ'_ortho hμ'_term
    have hae := hQ_ae_zero μ' hμ'_supp hμ'_term
    have hcongr : ∫ x : ℝ, x ^ k ∂μ' =
        ∫ x : ℝ, (∑ j ∈ Finset.range N, c j * (favardPoly H ψ₀ j).eval x) ∂μ' := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      have h1 := heval x
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at h1
      rw [h1, hx, add_zero]
    rw [hcongr, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_const_mul]
      have hj_lt : (j : ℕ∞) < krylovDim H ψ₀ := hN j (Finset.mem_range.mp hj)
      have h0_lt : (0 : ℕ∞) < krylovDim H ψ₀ := krylovDim_pos H hψ
      have hor := hμ'_ortho 0 j h0_lt hj_lt
      simp only [favardPoly_zero, Polynomial.eval_one, one_mul] at hor
      rw [hor]
    · intro j _
      obtain ⟨M, -, hM⟩ := (specCutSymbol H hH
        (fun x : ℝ ↦ ((c j * (favardPoly H ψ₀ j).eval x : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (favardPoly H ψ₀ j).continuous)).continuousOn).exists_bound
      refine Integrable.of_bound
        (continuous_const.mul (favardPoly H ψ₀ j).continuous).aestronglyMeasurable M ?_
      filter_upwards [ae_iff.mpr hμ'_supp] with x hx
      have hMx := hM x
      rw [specCutSymbol_apply_of_mem _ _ _ _ hx, Complex.norm_real] at hMx
      exact hMx
  have hreal_eq : ∫ x : ℝ, x ^ k ∂ν = ∫ x : ℝ, x ^ k ∂(spectralMeasure H hH ψ₀) := by
    rw [hint_eq ν hν_supp hν_ortho hν_term,
      hint_eq (spectralMeasure H hH ψ₀) (spectralMeasure_compl_spectrum H hH ψ₀)
        (fun j k' hj _ ↦ favardPoly_orthonormal hH hψ ((lt_krylovDim_iff H ψ₀ j).mp hj))
        hμ_term]
  rw [moment_eq_integral H hH ψ₀ k]
  have hpowC : (fun x : ℝ ↦ (x : ℂ) ^ k) = fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ) := by
    ext x; simp
  have h1 : ∫ x : ℝ, (x : ℂ) ^ k ∂ν = ((∫ x : ℝ, x ^ k ∂ν : ℝ) : ℂ) := by
    rw [hpowC]
    simpa using integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x ^ k) (μ := ν)
  have h2 : ∫ x : ℝ, (x : ℂ) ^ k ∂(spectralMeasure H hH ψ₀) =
      ((∫ x : ℝ, x ^ k ∂(spectralMeasure H hH ψ₀) : ℝ) : ℂ) := by
    rw [hpowC]
    simpa using integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x ^ k)
      (μ := spectralMeasure H hH ψ₀)
  rw [h1, h2, hreal_eq]

end KrylovDimensionAndBasis

section KrylovMatrixAndChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Symmetric real-entry tridiagonal Jacobi matrix of size `len × len` built from diagonal
`a (k + i)` and off-diagonal `b (k + i + 1)` (`main.tex:231-239`). -/
def tridiagonalJacobi (a b : ℕ → ℝ) (k len : ℕ) : Matrix (Fin len) (Fin len) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then (a (k + i.1) : ℂ)
    else if i.1 + 1 = j.1 then (b (k + i.1 + 1) : ℂ)
    else if j.1 + 1 = i.1 then (b (k + j.1 + 1) : ℂ)
    else 0

/-- The `m × m` Krylov (Jacobi) matrix `J` associated with `(H, ψ₀)` (`main.tex:231-239`). -/
def krylovMatrix (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  tridiagonalJacobi (lanczosA H ψ₀) (lanczosB H ψ₀) 0 m

/-- Entry formula for `tridiagonalJacobi`. -/
theorem tridiagonalJacobi_apply (a b : ℕ → ℝ) (k len : ℕ) (i j : Fin len) :
    tridiagonalJacobi a b k len i j =
      if i.1 = j.1 then (a (k + i.1) : ℂ)
      else if i.1 + 1 = j.1 then (b (k + i.1 + 1) : ℂ)
      else if j.1 + 1 = i.1 then (b (k + j.1 + 1) : ℂ)
      else 0 := by
  unfold tridiagonalJacobi; rfl

omit [CompleteSpace E] in
/-- `krylovMatrix` is `tridiagonalJacobi` starting at index `0`. -/
theorem krylovMatrix_eq_tridiagonalJacobi (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) :
    krylovMatrix H ψ₀ m = tridiagonalJacobi (lanczosA H ψ₀) (lanczosB H ψ₀) 0 m := by
  unfold krylovMatrix; rfl

/-- Every `tridiagonalJacobi` matrix with real entries `(a, b)` is Hermitian. -/
theorem tridiagonalJacobi_isHermitian (a b : ℕ → ℝ) (k len : ℕ) :
    (tridiagonalJacobi a b k len).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tridiagonalJacobi, Matrix.of_apply]
  by_cases h1 : i.1 = j.1
  · simp [h1]
  · by_cases h2 : i.1 + 1 = j.1
    · have hne : j.1 ≠ i.1 := Ne.symm h1
      have hnot : ¬ j.1 + 1 = i.1 := by omega
      simp [h1, h2, hne, hnot]
    · by_cases h3 : j.1 + 1 = i.1
      · have hne : j.1 ≠ i.1 := Ne.symm h1
        simp [h1, h2, h3, hne]
      · have hne : j.1 ≠ i.1 := Ne.symm h1
        simp [h1, h2, h3, hne]

omit [CompleteSpace E] in
/-- The Krylov matrix `J` is Hermitian. -/
theorem krylovMatrix_isHermitian (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) :
    (krylovMatrix H ψ₀ m).IsHermitian :=
  tridiagonalJacobi_isHermitian _ _ 0 m

/-- Matrix elements of `krylovMatrix H ψ₀ m` equal `⟪K_i, H K_j⟫` (`main.tex:229,393`)
whenever `m ≤ krylovDim H ψ₀`. -/
theorem krylovMatrix_apply_eq_inner {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) (i j : Fin m) :
    krylovMatrix H ψ₀ m i j = ⟪krylovVec H ψ₀ i.1, H (krylovVec H ψ₀ j.1)⟫_ℂ := by
  have hi_ne : krylovVec H ψ₀ i.1 ≠ 0 :=
    (lt_krylovDim_iff H ψ₀ i.1).mp (lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hm)
  rw [lanczos_recurrence H ψ₀ j.1, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right,
    inner_krylovVec_eq_ite hH hψ hi_ne, inner_krylovVec_eq_ite hH hψ hi_ne]
  have hprev : ⟪krylovVec H ψ₀ i.1, lanczosPrev H ψ₀ j.1⟫_ℂ =
      if i.1 + 1 = j.1 then 1 else 0 := by
    cases hj : j.1 with
    | zero => simp
    | succ p =>
      simp only [lanczosPrev_succ]
      rw [inner_krylovVec_eq_ite hH hψ hi_ne]
      simp only [Nat.add_right_cancel_iff]
  rw [hprev]
  unfold krylovMatrix tridiagonalJacobi
  simp only [Matrix.of_apply, zero_add]
  by_cases h1 : i.1 = j.1
  · simp [h1]
  · by_cases h2 : i.1 + 1 = j.1
    · have h3 : ¬ i.1 = j.1 + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h3 : j.1 + 1 = i.1
      · have h3' : i.1 = j.1 + 1 := h3.symm
        simp only [h1, h2, h3, ↓reduceIte]
        rw [h3']
        simp
      · have h3' : ¬ i.1 = j.1 + 1 := fun h ↦ h3 h.symm
        simp [h1, h2, h3, h3']

/-- Krylov chain amplitude `ψ_n(t) = ⟪K_n, e^{-iHt} ψ₀⟫` (`main.tex:244`). -/
def krylovAmp (H : E →L[ℂ] E) (ψ₀ : E) (n : ℕ) (t : ℝ) : ℂ :=
  ⟪krylovVec H ψ₀ n, timeEvolution H t ψ₀⟫_ℂ

/-- Initial conditions `ψ_0(0) = 1` and `ψ_{n+1}(0) = 0` (`main.tex:250`). -/
theorem krylovAmp_zero_zero (H : E →L[ℂ] E) {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) :
    krylovAmp H ψ₀ 0 0 = 1 := by
  unfold krylovAmp
  rw [krylovVec_zero, timeEvolution_zero, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem krylovAmp_succ_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (n : ℕ) :
    krylovAmp H ψ₀ (n + 1) 0 = 0 := by
  unfold krylovAmp
  rw [timeEvolution_zero, one_apply_eq_self]
  simpa [krylovVec_zero] using inner_krylovVec_eq_zero_of_ne hH hψ (Nat.succ_ne_zero n)

/-- Krylov chain tight-binding Schrödinger ODE (`main.tex:248`):
`i ψ̇_n(t) = b_n ψ_{n-1}(t) + a_n ψ_n(t) + b_{n+1} ψ_{n+1}(t)` (with `ψ_{-1}(t) = 0`). -/
theorem hasDerivAt_krylovAmp {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (ψ₀ : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (krylovAmp H ψ₀ n)
      ((-Complex.I) * ((lanczosB H ψ₀ n : ℂ) * ⟪lanczosPrev H ψ₀ n, timeEvolution H t ψ₀⟫_ℂ +
        (lanczosA H ψ₀ n : ℂ) * krylovAmp H ψ₀ n t +
        (lanczosB H ψ₀ (n + 1) : ℂ) * krylovAmp H ψ₀ (n + 1) t)) t := by
  have h1 := (((innerSL ℂ (krylovVec H ψ₀ n)).hasFDerivAt
    (x := timeEvolution H t ψ₀)).restrictScalars ℝ).comp_hasDerivAt t
      (hasDerivAt_timeEvolution_apply H t ψ₀)
  have h1' : HasDerivAt (krylovAmp H ψ₀ n)
      (((innerSL ℂ (krylovVec H ψ₀ n)).restrictScalars ℝ)
        ((-Complex.I) • H (timeEvolution H t ψ₀))) t := h1
  refine h1'.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, inner_smul_right]
  have hsym : ⟪H (krylovVec H ψ₀ n), timeEvolution H t ψ₀⟫_ℂ =
      ⟪krylovVec H ψ₀ n, H (timeEvolution H t ψ₀)⟫_ℂ :=
    hH.isSymmetric (krylovVec H ψ₀ n) (timeEvolution H t ψ₀)
  rw [← hsym, lanczos_recurrence H ψ₀ n]
  simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal, krylovAmp]
  ring

/-- Mean position on the Krylov chain `C(t) = ∑_{n=0}^{m-1} n |ψ_n(t)|²` (`main.tex:252`). -/
def meanPosition (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ n : Fin m, (n : ℝ) * ‖krylovAmp H ψ₀ n t‖ ^ 2

theorem meanPosition_nonneg (H : E →L[ℂ] E) (ψ₀ : E) (m : ℕ) (t : ℝ) :
    0 ≤ meanPosition H ψ₀ m t :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg n.1) (sq_nonneg _)

theorem meanPosition_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) (m : ℕ) : meanPosition H ψ₀ m 0 = 0 := by
  unfold meanPosition
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  cases hn : n.1 with
  | zero => simp
  | succ k => simp [krylovAmp_succ_zero hH hψ k]

/-- Finite Jacobi continued fraction evaluator (`main.tex:309-311`):
`G_k(z) = 1 / (z - a_k - b_{k+1}^2 * G_{k+1}(z))`. -/
def jacobiContFrac (a b : ℕ → ℝ) : ℕ → ℕ → ℂ → ℂ
  | _, 0, _ => 0
  | k, 1, z => (z - (a k : ℂ))⁻¹
  | k, len + 2, z => (z - (a k : ℂ) - (b (k + 1) : ℂ) ^ 2 * jacobiContFrac a b (k + 1) (len +
    1) z)⁻¹

/-- For any Hermitian matrix `J` and `z : ℂ` with `z.im ≠ 0`, `z • 1 - J` is nonsingular
(`IsUnit (z • 1 - J)`). -/
theorem isUnit_smul_one_sub_of_isHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
    (hJ : J.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - J) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hJv : J *ᵥ v = z • v := by
    have hsub : (z • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v - J *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv0
    have := sub_eq_zero.mp hsub
    simpa [Matrix.smul_mulVec] using this.symm
  -- Take inner product `vᴴ (J v) = z ‖v‖²`; Hermiticity forces `vᴴ (J v) ∈ ℝ`, so `z.im = 0`.
  have hv_pos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have hex : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv_ne
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, by positivity⟩
  have hdot_eq : dotProduct (star v) (J *ᵥ v) = z * (∑ i : Fin n, (‖v i‖ ^ 2 : ℂ)) := by
    rw [hJv, dotProduct_smul, smul_eq_mul]
    congr 1
    change ∑ i : Fin n, star (v i) * v i = ∑ i : Fin n, (‖v i‖ ^ 2 : ℂ)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hreal : star (dotProduct (star v) (J *ᵥ v)) = dotProduct (star v) (J *ᵥ v) := by
    calc star (dotProduct (star v) (J *ᵥ v))
        = dotProduct (star (J *ᵥ v)) v := by
            simp [dotProduct, mul_comm]
      _ = dotProduct (star v ᵥ* Jᴴ) v := by rw [Matrix.star_mulVec]
      _ = dotProduct (star v ᵥ* J) v := by rw [hJ.eq]
      _ = dotProduct (star v) (J *ᵥ v) := (Matrix.dotProduct_mulVec (star v) J v).symm
  have him0 : (dotProduct (star v) (J *ᵥ v)).im = 0 := by
    have := congrArg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [hdot_eq] at him0
  have hsumC : (∑ i : Fin n, (‖v i‖ ^ 2 : ℂ)) = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsumC, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re] at him0
  exact hz ((mul_eq_zero.mp him0).resolve_right hv_pos.ne')

/-- Exact continued-fraction identity for the `(0, 0)` resolvent entry of a finite tridiagonal
Jacobi matrix (`main.tex:308-312`):
`((z I - J_{k, len})⁻¹)_{0, 0} = jacobiContFrac a b k len z` for all `z.im ≠ 0` and `len ≥ 1`. -/
theorem tridiagonalJacobi_resolvent_zero_zero (a b : ℕ → ℝ) (k len : ℕ) (hlen : 0 < len)
    {z : ℂ} (hz : z.im ≠ 0) :
    ((z • (1 : Matrix (Fin len) (Fin len) ℂ) - tridiagonalJacobi a b k len)⁻¹)
      ⟨0, hlen⟩ ⟨0, hlen⟩ = jacobiContFrac a b k len z := by
  induction len generalizing k with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      -- `len = 1`
      set M : Matrix (Fin 1) (Fin 1) ℂ := z • 1 - tridiagonalJacobi a b k 1
      have hunit : IsUnit M :=
        isUnit_smul_one_sub_of_isHermitian (tridiagonalJacobi_isHermitian a b k 1) hz
      have hmul : M * M⁻¹ = 1 :=
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      have h00 : (M * M⁻¹) 0 0 = 1 := by rw [hmul]; simp
      simp only [Matrix.mul_apply, Fin.sum_univ_one] at h00
      have hM00 : M 0 0 = z - (a k : ℂ) := by
        simp [M, tridiagonalJacobi]
      rw [hM00] at h00
      have hinv : M⁻¹ 0 0 = (z - (a k : ℂ))⁻¹ := eq_inv_of_mul_eq_one_right h00
      simpa [jacobiContFrac] using hinv
    | succ d =>
      -- `len = d + 2`: Schur-complement step via `(z I - J) * v = e_0`.
      set M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ := z • 1 - tridiagonalJacobi a b k (d + 2)
      set M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := z • 1 - tridiagonalJacobi a b (k + 1) (d + 1)
      have hunitM : IsUnit M :=
        isUnit_smul_one_sub_of_isHermitian (tridiagonalJacobi_isHermitian a b k (d + 2)) hz
      have hunitM' : IsUnit M' :=
        isUnit_smul_one_sub_of_isHermitian (tridiagonalJacobi_isHermitian a b (k + 1) (d + 1)) hz
      let e0 : Fin (d + 2) → ℂ := Pi.single 0 1
      let e0' : Fin (d + 1) → ℂ := Pi.single 0 1
      let v : Fin (d + 2) → ℂ := M⁻¹ *ᵥ e0
      have hMv : M *ᵥ v = e0 := by
        dsimp [v]
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hunitM), Matrix.one_mulVec]
      have hv0_eq : v 0 = M⁻¹ 0 0 := by
        simp [v, e0]
      -- Row 0 of `M *ᵥ v = e0`: `(z - a k) * v 0 - b (k + 1) * v 1 = 1`.
      have hrow0 : (z - (a k : ℂ)) * v 0 - (b (k + 1) : ℂ) * v 1 = 1 := by
        have h0 := congrFun hMv 0
        simp only [e0, Pi.single_eq_same, Matrix.mulVec, dotProduct] at h0
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0
        have htail : ∑ i : Fin d, M 0 i.succ.succ * v i.succ.succ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hM0 : M 0 i.succ.succ = 0 := by
            simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              tridiagonalJacobi, Matrix.of_apply, smul_eq_mul]
            have h1 : (0 : Fin (d + 2)) ≠ i.succ.succ := Fin.succ_ne_zero _ |>.symm
            simp [h1]
          rw [hM0, zero_mul]
        rw [htail, add_zero] at h0
        have hM00 : M 0 0 = z - (a k : ℂ) := by simp [M, tridiagonalJacobi]
        have hM01 : M 0 (Fin.succ 0) = -(b (k + 1) : ℂ) := by
          simp [M, tridiagonalJacobi]
        rw [hM00, hM01] at h0
        have hv1 : v (Fin.succ 0) = v 1 := rfl
        rw [hv1] at h0
        linear_combination h0
      -- Tail rows `1 .. d+1` give `M' *ᵥ v' = (b (k + 1) * v 0) • e0'`.
      let v' : Fin (d + 1) → ℂ := fun i ↦ v i.succ
      have hM'v' : M' *ᵥ v' = ((b (k + 1) : ℂ) * v 0) • e0' := by
        ext i
        have hi := congrFun hMv i.succ
        simp only [e0, Pi.single_eq_of_ne (Fin.succ_ne_zero i), Matrix.mulVec, dotProduct] at hi
        rw [Fin.sum_univ_succ] at hi
        have hM_sub : ∀ j : Fin (d + 1), M i.succ j.succ = M' i j := by
          intro j
          simp only [M, M', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            tridiagonalJacobi, Matrix.of_apply, Fin.succ_inj, Fin.val_succ]
          congr 1
          have h1' : i.1 + 1 = j.1 + 1 ↔ i.1 = j.1 := by omega
          have h2' : i.1 + 1 + 1 = j.1 + 1 ↔ i.1 + 1 = j.1 := by omega
          have h3' : j.1 + 1 + 1 = i.1 + 1 ↔ j.1 + 1 = i.1 := by omega
          simp only [h1', h2', h3']
          split_ifs
          · congr 2; omega
          · congr 2; omega
          · congr 2; omega
          · rfl
        have hsum_eq : ∑ j : Fin (d + 1), M i.succ j.succ * v j.succ = (M' *ᵥ v') i := by
          simp only [Matrix.mulVec, dotProduct, v']
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hM_sub j]
        rw [hsum_eq] at hi
        have hcol0 : M i.succ 0 = if i = 0 then -(b (k + 1) : ℂ) else 0 := by
          by_cases hi0 : i = 0
          · subst hi0; simp [M, tridiagonalJacobi]
          · simp only [hi0, ↓reduceIte, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              tridiagonalJacobi, Matrix.of_apply, smul_eq_mul, Fin.val_zero, Fin.val_succ]
            have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
            have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
            have h1 : ¬ i.1 + 1 = 0 := by omega
            have h2 : ¬ i.1 + 1 + 1 = 0 := by omega
            have h3 : ¬ 0 + 1 = i.1 + 1 := by omega
            simp only [hne, h1, h2, h3, ↓reduceIte, mul_zero, sub_zero]
        rw [hcol0] at hi
        simp only [Pi.smul_apply, smul_eq_mul, e0']
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, Pi.single_eq_same, mul_one] at hi ⊢
          linear_combination hi
        · simp only [hi0, ↓reduceIte, zero_mul, zero_add, Pi.single_eq_of_ne hi0,
            mul_zero] at hi ⊢
          exact hi
      -- Invert `M'` to express `v 1 = v' 0 = b (k + 1) * v 0 * (M'⁻¹ 0 0)`.
      have hv' : v' = ((b (k + 1) : ℂ) * v 0) • (M'⁻¹ *ᵥ e0') := by
        calc v' = (M'⁻¹ * M') *ᵥ v' := by
              rw [Matrix.nonsing_inv_mul M' ((Matrix.isUnit_iff_isUnit_det _).mp hunitM'),
                Matrix.one_mulVec]
          _ = M'⁻¹ *ᵥ (M' *ᵥ v') := (Matrix.mulVec_mulVec _ _ _).symm
          _ = M'⁻¹ *ᵥ (((b (k + 1) : ℂ) * v 0) • e0') := by rw [hM'v']
          _ = ((b (k + 1) : ℂ) * v 0) • (M'⁻¹ *ᵥ e0') := Matrix.mulVec_smul _ _ _
      have hv1_eq : v 1 = (b (k + 1) : ℂ) * v 0 * jacobiContFrac a b (k + 1) (d + 1) z := by
        have h0 := congrFun hv' 0
        have hM'00 : (M'⁻¹ *ᵥ e0') 0 = M'⁻¹ 0 0 := by simp [e0']
        have hih := ih (k + 1) (Nat.succ_pos d)
        change M'⁻¹ 0 0 = jacobiContFrac a b (k + 1) (d + 1) z at hih
        change v 1 = ((b (k + 1) : ℂ) * v 0) * (M'⁻¹ *ᵥ e0') 0 at h0
        rw [h0, hM'00, hih]
      -- Plug `hv1_eq` into `hrow0` and solve for `v 0`.
      rw [hv1_eq] at hrow0
      have hfac : (z - (a k : ℂ) - (b (k + 1) : ℂ) ^ 2 * jacobiContFrac a b (k + 1) (d + 1) z) *
          v 0 = 1 := by
        linear_combination hrow0
      have hsol : v 0 = (z - (a k : ℂ) - (b (k + 1) : ℂ) ^ 2 *
          jacobiContFrac a b (k + 1) (d + 1) z)⁻¹ := eq_inv_of_mul_eq_one_right hfac
      simpa [jacobiContFrac, hv0_eq] using hsol

end KrylovMatrixAndChain

end Papers.arxiv_2510_11786

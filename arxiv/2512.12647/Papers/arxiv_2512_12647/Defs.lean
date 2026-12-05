/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Ege Özkan, "Expected values for SUSY hierarchies of Jaynes-Cummings Hamiltonians",
   arXiv:2512.12647 (v3), https://arxiv.org/abs/2512.12647v3, DOI:
   https://doi.org/10.1088/1402-4896/ae6e2c. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Canonical Carriers and Hamiltonians for SUSY Jaynes-Cummings Hierarchies

Canonical Fock-space and two-level atomic-spinor foundations for `arXiv:2512.12647v3`
(`26_JCarxiv_revised2.tex`, Section 2 and Section 3).

## Main declarations

* `Papers.arxiv_2512_12647.fockState`, `Papers.arxiv_2512_12647.fockBasis`:
  normalized photon number states $|n\rangle$ forming a `HilbertBasis ℕ ℂ (SymFock ℂ)`.
* `Papers.arxiv_2512_12647.annihil`, `Papers.arxiv_2512_12647.create`,
  `Papers.arxiv_2512_12647.numOp`, `Papers.arxiv_2512_12647.ccr_commutator`:
  single-mode bosonic ladder operators $a^-, a^+$ and number operator $N = a^+ a^-$ satisfying
  $[a^-, a^+] = 1$ on $\mathcal{D}(N)$.
* `Papers.arxiv_2512_12647.coherentCoeff`, `Papers.arxiv_2512_12647.hasSum_coherentState`,
  `Papers.arxiv_2512_12647.annihil_coherentState`,
  `Papers.arxiv_2512_12647.inner_coherentState_numOp`:
  Glauber coherent state expansion and mean photon number $|\alpha|^2$.
* `Papers.arxiv_2512_12647.JCHilbert`, `Papers.arxiv_2512_12647.spinMatrixOp`,
  `Papers.arxiv_2512_12647.pauliOp`, `Papers.arxiv_2512_12647.sigmaZ`,
  `Papers.arxiv_2512_12647.spinFlipCreate`:
  atom-field Hilbert space $\mathbb{C}^2 \otimes \mathcal{F}$ and spin-field operators.
* `Papers.arxiv_2512_12647.detuning`, `Papers.arxiv_2512_12647.jcHamiltonian`,
  `Papers.arxiv_2512_12647.jcPartnerHamiltonian`,
  `Papers.arxiv_2512_12647.excitationNumber`:
  detuning parameter, Jaynes-Cummings Hamiltonian, $k$-SUSY partner Hamiltonians, and
  excitation number operator $N_{\mathrm{e}}$.

## Source correspondence

Corresponds to `26_JCarxiv_revised2.tex`:
Eqs. (2.1)--(2.6), Eq. (2.15),
and Eq. (3.9).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_12647

open Complex Filter Set Submodule SymmetricFock PaperLib.SymmetricFock TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

/-! ### 1. Single-Mode Bosonic Fock Space and Number Basis -/

/-- Normalized $n$-photon number state $|n\rangle = \psi_n$ in the 1-mode symmetric Fock space
`SymFock ℂ`. -/
@[expose] def fockState (n : ℕ) : SymFock ℂ := sectorIncl n (symPow n (1 : ℂ))

/-- Unfolding lemma for `fockState`. -/
theorem fockState_def (n : ℕ) : fockState n = sectorIncl n (symPow n (1 : ℂ)) := by rfl

@[simp] theorem fockState_apply_same (n : ℕ) : fockState n n = symPow n (1 : ℂ) :=
  sectorIncl_apply_same n _

/-- Off-diagonal sector components of `fockState n` vanish in `SymFock ℂ`. -/
theorem fockState_apply_of_ne {n m : ℕ} (h : m ≠ n) : fockState n m = 0 :=
  sectorIncl_apply_of_ne h _

@[simp] theorem norm_fockState (n : ℕ) : ‖fockState n‖ = 1 := by
  rw [fockState_def, norm_sectorIncl, norm_symPow, norm_one, one_pow]

@[simp] theorem fockState_zero : fockState 0 = vacuum := by rfl

/-- Orthonormality of the Fock number states `⟨m|n⟩ = δ_{mn}`. -/
theorem inner_fockState (m n : ℕ) :
    ⟪fockState m, fockState n⟫_ℂ = if m = n then 1 else 0 := by
  rw [fockState_def, inner_sectorIncl_left]
  by_cases h : m = n
  · subst h
    simp [fockState_apply_same]
  · simp [h, fockState_apply_of_ne h]

/-- The Fock number states `fockState n` form an orthonormal family in `SymFock ℂ`. -/
theorem orthonormal_fockState : Orthonormal ℂ fockState :=
  orthonormal_iff_ite.mpr inner_fockState

/-- In the 1-mode Fock space `SymFock ℂ`, the $n$-particle symmetric sector `SymSector ℂ n` is
spanned by `symPow n 1`. -/
theorem span_symPow_one (n : ℕ) :
    Submodule.span ℂ ({symPow n (1 : ℂ)} : Set (SymSector ℂ n)) = ⊤ := by
  let S := Submodule.span ℂ ({symPow n (1 : ℂ)} : Set (SymSector ℂ n))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hcl : IsClosed (S : Set (SymSector ℂ n)) := S.isClosed_of_finiteDimensional
  have hrange : Set.range (symPow (H := ℂ) n) ⊆ (S : Set (SymSector ℂ n)) := by
    rintro _ ⟨z, rfl⟩
    rw [show z = z • (1 : ℂ) from ((smul_eq_mul z 1).trans (mul_one z)).symm, symPow_smul]
    exact S.smul_mem (z ^ n) (Submodule.subset_span rfl)
  have hspan : Submodule.span ℂ (Set.range (symPow (H := ℂ) n)) ≤ S :=
    Submodule.span_le.mpr hrange
  have htop : (Submodule.span ℂ (Set.range (symPow (H := ℂ) n))).topologicalClosure ≤ S := by
    change closure (Submodule.span ℂ (Set.range (symPow (H := ℂ) n)) : Set (SymSector ℂ n)) ≤ S
    exact (closure_mono hspan).trans hcl.closure_eq.le
  exact top_le_iff.mp (topologicalClosure_span_range_symPow (H := ℂ) n ▸ htop)

/-- Every vector in `SymSector ℂ n` is a scalar multiple of `symPow n 1`. -/
theorem symSector_eq_smul_symPow_one (n : ℕ) (ψ : SymSector ℂ n) :
    ∃ c : ℂ, ψ = c • symPow n (1 : ℂ) := by
  have hmem : ψ ∈ Submodule.span ℂ ({symPow n (1 : ℂ)} : Set (SymSector ℂ n)) := by
    rw [span_symPow_one]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc.symm⟩

private lemma sectorIncl_eq_lp_single (n : ℕ) (ψ : SymSector ℂ n) :
    sectorIncl n ψ = lp.single 2 n ψ := by
  refine lp.ext (funext fun m ↦ ?_)
  by_cases h : m = n
  · subst h; rw [sectorIncl_apply_same, lp.single_apply_self]
  · rw [sectorIncl_apply_of_ne h, lp.single_apply_ne 2 n ψ h]

/-- The span of the number states `{|n⟩}` is dense in `SymFock ℂ`. -/
theorem top_le_topologicalClosure_span_fockState :
    ⊤ ≤ (Submodule.span ℂ (Set.range fockState)).topologicalClosure := by
  let S₀ := Submodule.span ℂ (Set.range fockState)
  let K := S₀.topologicalClosure
  have hfin : (FiniteParticleSubmodule ℂ : Set (SymFock ℂ)) ⊆ (K : Set (SymFock ℂ)) := by
    intro Ψ hΨ
    have hs : HasSum (fun n : ℕ ↦ sectorIncl n (Ψ n)) Ψ :=
      (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) Ψ).congr_fun fun n ↦
        (sectorIncl_eq_lp_single n (Ψ n)).symm
    have hsupp : ∀ n ∉ hΨ.toFinset, sectorIncl n (Ψ n) = 0 := fun n hn ↦ by
      have h0 : Ψ n = 0 := by
        by_contra hne
        exact hn (hΨ.mem_toFinset.mpr hne)
      rw [h0, map_zero]
    have hsum : Ψ = ∑ n ∈ hΨ.toFinset, sectorIncl n (Ψ n) :=
      (hasSum_sum_of_ne_finset_zero hsupp).unique hs |>.symm
    rw [hsum]
    refine K.sum_mem fun n _ ↦ ?_
    obtain ⟨c, hc⟩ := symSector_eq_smul_symPow_one n (Ψ n)
    rw [hc, map_smul]
    exact K.smul_mem c (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  have hdense : (⊤ : Set (SymFock ℂ)) ⊆ closure (FiniteParticleSubmodule ℂ : Set (SymFock ℂ)) :=
    fun Ψ _ ↦ dense_finiteParticleSubmodule Ψ
  exact SetLike.coe_subset_coe.mp <|
    hdense.trans ((closure_mono hfin).trans
      (Submodule.isClosed_topologicalClosure S₀).closure_eq.le)

/-- Canonical `HilbertBasis ℕ ℂ (SymFock ℂ)` given by the Fock number states $|n\rangle$. -/
def fockBasis : HilbertBasis ℕ ℂ (SymFock ℂ) :=
  HilbertBasis.mk orthonormal_fockState top_le_topologicalClosure_span_fockState

@[simp] theorem coe_fockBasis (n : ℕ) : fockBasis n = fockState n := by
  simp [fockBasis]

/-- Series expansion of any Fock vector in the number basis `|n⟩`. -/
theorem hasSum_fockBasis (Ψ : SymFock ℂ) :
    HasSum (fun n : ℕ ↦ ⟪fockState n, Ψ⟫_ℂ • fockState n) Ψ := by
  simpa [HilbertBasis.repr_apply_apply] using fockBasis.hasSum_repr Ψ

/-- Parseval identity `∑' n, ‖⟪|n⟩, Ψ⟫‖^2 = ‖Ψ‖^2` in `SymFock ℂ`. -/
theorem hasSum_norm_sq_fockBasis (Ψ : SymFock ℂ) :
    HasSum (fun n : ℕ ↦ ‖⟪fockState n, Ψ⟫_ℂ‖ ^ 2) (‖Ψ‖ ^ 2) := by
  have hs := Complex.reCLM.hasSum (fockBasis.hasSum_inner_mul_inner Ψ Ψ)
  have hlhs : (fun n : ℕ ↦
      Complex.reCLM (⟪Ψ, fockBasis n⟫_ℂ * ⟪fockBasis n, Ψ⟫_ℂ)) =
      fun n : ℕ ↦ ‖⟪fockState n, Ψ⟫_ℂ‖ ^ 2 := by
    ext n
    change (⟪Ψ, fockBasis n⟫_ℂ * ⟪fockBasis n, Ψ⟫_ℂ).re = ‖⟪fockState n, Ψ⟫_ℂ‖ ^ 2
    rw [coe_fockBasis, ← inner_conj_symm Ψ (fockState n), Complex.conj_mul']
    norm_cast
  have hrhs : Complex.reCLM ⟪Ψ, Ψ⟫_ℂ = ‖Ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Ψ
  rw [hlhs, hrhs] at hs
  exact hs

/-! ### 2. Single-Mode Ladder Operators $a^\pm$, Number Operator $N$, and CCR -/

/-- Single-mode bosonic annihilation operator $a^- = a(1)$ on `SymFock ℂ`. -/
@[expose] def annihil : SymFock ℂ →ₗ.[ℂ] SymFock ℂ := annihilOp (1 : ℂ)

/-- Single-mode bosonic creation operator $a^+ = a^*(1)$ on `SymFock ℂ`. -/
@[expose] def create : SymFock ℂ →ₗ.[ℂ] SymFock ℂ := createOp (1 : ℂ)

/-- Single-mode photon number operator $N = a^+ a^-$ on `SymFock ℂ`. -/
@[expose] def numOp : SymFock ℂ →ₗ.[ℂ] SymFock ℂ := numberOp (H := ℂ)

theorem annihil_def : annihil = annihilOp (1 : ℂ) := by rfl
theorem create_def : create = createOp (1 : ℂ) := by rfl
theorem numOp_def : numOp = numberOp (H := ℂ) := by rfl

@[simp] theorem annihil_domain : annihil.domain = (numberOpSqrt (H := ℂ)).domain := by rfl
@[simp] theorem create_domain : create.domain = (numberOpSqrt (H := ℂ)).domain := by rfl
@[simp] theorem numOp_domain : numOp.domain = (numberOp (H := ℂ)).domain := by rfl

/-- The domain of `numOp` is contained in `annihil.domain`. -/
theorem numOp_domain_le_annihil_domain : numOp.domain ≤ annihil.domain :=
  numberOp_domain_le_numberOpSqrt_domain

/-- The domain of `numOp` is contained in `create.domain`. -/
theorem numOp_domain_le_create_domain : numOp.domain ≤ create.domain :=
  numberOp_domain_le_numberOpSqrt_domain

/-- `annihil` maps `numOp.domain` into `annihil.domain`. -/
theorem annihil_mem_annihil_domain {u : SymFock ℂ} (hu : u ∈ numOp.domain) :
    annihil ⟨u, numOp_domain_le_annihil_domain hu⟩ ∈ annihil.domain :=
  annihilOp_mem_numberOpSqrt_domain (1 : ℂ) hu

/-- `create` maps `numOp.domain` into `annihil.domain`. -/
theorem create_mem_annihil_domain {u : SymFock ℂ} (hu : u ∈ numOp.domain) :
    create ⟨u, numOp_domain_le_create_domain hu⟩ ∈ annihil.domain :=
  createOp_mem_numberOpSqrt_domain (1 : ℂ) hu

/-- Every number state `fockState n` lies in `numOp.domain`. -/
theorem fockState_mem_numOp_domain (n : ℕ) : fockState n ∈ numOp.domain := by
  rw [numOp_domain, mem_numberOp_domain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun m hm ↦ ?_
  have hne : m ≠ n := by simpa using hm
  rw [fockState_apply_of_ne hne, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- Every number state `fockState n` lies in `annihil.domain` (= `create.domain`). -/
theorem fockState_mem_annihil_domain (n : ℕ) : fockState n ∈ annihil.domain :=
  numOp_domain_le_annihil_domain (fockState_mem_numOp_domain n)

/-- $a^- |0\rangle = 0$. -/
theorem annihil_fockState_zero :
    annihil ⟨fockState 0, fockState_mem_annihil_domain 0⟩ = 0 :=
  annihilOp_vacuum (1 : ℂ)

/-- $a^- |n+1\rangle = \sqrt{n+1}\,|n\rangle$. -/
theorem annihil_fockState_succ (n : ℕ) :
    annihil ⟨fockState (n + 1), fockState_mem_annihil_domain (n + 1)⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState n := by
  refine lp.ext (funext fun m ↦ ?_)
  change annihilSector m (1 : ℂ) (fockState (n + 1) (m + 1)) =
    (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState n) m
  by_cases h : m = n
  · subst h
    rw [fockState_apply_same, annihilSector_symPow, lp.coeFn_smul, Pi.smul_apply,
      fockState_apply_same]
    have h1 : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 := by simp
    rw [h1, mul_one]
  · have hm1 : m + 1 ≠ n + 1 := fun h1 ↦ h (Nat.succ.inj h1)
    rw [fockState_apply_of_ne hm1, map_zero, lp.coeFn_smul, Pi.smul_apply,
      fockState_apply_of_ne h, smul_zero]

/-- $a^+ |n\rangle = \sqrt{n+1}\,|n+1\rangle$. -/
theorem create_fockState (n : ℕ) :
    create ⟨fockState n, fockState_mem_annihil_domain n⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState (n + 1) := by
  have h : ∀ m : ℕ, create ⟨fockState n, fockState_mem_annihil_domain n⟩ m =
      (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState (n + 1)) m := by
    intro m
    cases m with
    | zero =>
      have hz : createOp (1 : ℂ) ⟨fockState n, fockState_mem_annihil_domain n⟩ 0 = 0 := rfl
      change createOp (1 : ℂ) ⟨fockState n, fockState_mem_annihil_domain n⟩ 0 = _
      rw [hz, lp.coeFn_smul, Pi.smul_apply,
        fockState_apply_of_ne (Nat.zero_ne_add_one n), smul_zero]
    | succ k =>
      change createSector k (1 : ℂ) (fockState n k) =
        (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState (n + 1)) (k + 1)
      by_cases h : k = n
      · subst h
        rw [fockState_apply_same, createSector_symPow_self, lp.coeFn_smul, Pi.smul_apply,
          fockState_apply_same]
      · have hk1 : k + 1 ≠ n + 1 := fun h1 ↦ h (Nat.succ.inj h1)
        rw [fockState_apply_of_ne h, map_zero, lp.coeFn_smul, Pi.smul_apply,
          fockState_apply_of_ne hk1, smul_zero]
  exact lp.ext (funext h)

/-- $N |n\rangle = n |n\rangle$. -/
theorem numOp_fockState (n : ℕ) :
    numOp ⟨fockState n, fockState_mem_numOp_domain n⟩ = (n : ℂ) • fockState n := by
  refine lp.ext (funext fun m ↦ ?_)
  change (numberOp (H := ℂ) ⟨fockState n, fockState_mem_numOp_domain n⟩) m =
    ((n : ℂ) • fockState n) m
  rw [numberOp_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [fockState_apply_of_ne h]

/-- On `numOp.domain`, `a^+ (a^- u) = N u` (`N = a^+ a^-`). -/
theorem create_annihil_eq_numOp {u : SymFock ℂ} (hu : u ∈ numOp.domain) :
    create ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩,
        annihil_mem_annihil_domain hu⟩ =
      numOp ⟨u, hu⟩ := by
  have h : ∀ m : ℕ, create ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩,
        annihil_mem_annihil_domain hu⟩ m = numOp ⟨u, hu⟩ m := by
    intro m
    cases m with
    | zero =>
      have hz : createOp (1 : ℂ) ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩,
          annihil_mem_annihil_domain hu⟩ 0 = 0 := by rfl
      change createOp (1 : ℂ) ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩,
        annihil_mem_annihil_domain hu⟩ 0 = numberOp (H := ℂ) ⟨u, hu⟩ 0
      rw [hz, numberOp_apply, Nat.cast_zero, zero_smul]
    | succ n =>
      change createSector n (1 : ℂ) (annihilSector n (1 : ℂ) (u (n + 1))) =
        ((n + 1 : ℕ) : ℂ) • u (n + 1)
      obtain ⟨c, hc⟩ := symSector_eq_smul_symPow_one (n + 1) (u (n + 1))
      rw [hc, map_smul, annihilSector_symPow,
        show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 by simp, mul_one,
        map_smul, map_smul, createSector_symPow_self, smul_smul, smul_smul, smul_smul,
        mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      congr 1; push_cast; ring
  exact lp.ext (funext h)

/-- On `numOp.domain`, `a^- (a^+ u) = N u + u`. -/
theorem annihil_create_eq_numOp_add_one {u : SymFock ℂ} (hu : u ∈ numOp.domain) :
    annihil ⟨create ⟨u, numOp_domain_le_create_domain hu⟩,
        create_mem_annihil_domain hu⟩ =
      numOp ⟨u, hu⟩ + u := by
  have hccr := annihilOp_createOp_sub_createOp_annihilOp (1 : ℂ) (1 : ℂ) hu
  have h1 : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 := by simp
  rw [h1, one_smul] at hccr
  have hca : createOp (1 : ℂ) ⟨annihilOp (1 : ℂ) ⟨u, numOp_domain_le_annihil_domain hu⟩,
      annihil_mem_annihil_domain hu⟩ = numOp ⟨u, hu⟩ :=
    create_annihil_eq_numOp hu
  exact (sub_eq_iff_eq_add.mp hccr).trans (by rw [hca, add_comm])

/-- Exact bosonic CCR `[a^-, a^+] = 1` on `numOp.domain`. -/
theorem ccr_commutator {u : SymFock ℂ} (hu : u ∈ numOp.domain) :
    annihil ⟨create ⟨u, numOp_domain_le_create_domain hu⟩,
        create_mem_annihil_domain hu⟩ -
      create ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩,
        annihil_mem_annihil_domain hu⟩ = u := by
  rw [annihil_create_eq_numOp_add_one hu, create_annihil_eq_numOp hu, add_sub_cancel_left]

/-- Formal adjointness `⟪a^- u, v⟫ = ⟪u, a^+ v⟫` on `annihil.domain`. -/
theorem inner_annihil_eq_inner_create (u v : annihil.domain) :
    ⟪annihil u, (v : SymFock ℂ)⟫_ℂ = ⟪(u : SymFock ℂ), create v⟫_ℂ :=
  inner_annihilOp_eq_inner_createOp (1 : ℂ) u v

/-! ### 3. Glauber Coherent States -/

/-- Coherent-state Fock coefficient $C_m(\alpha) = e^{-|\alpha|^2 / 2} \alpha^m / \sqrt{m!}$. -/
def coherentCoeff (α : ℂ) (m : ℕ) : ℂ :=
  Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ m / ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ)

theorem coherentCoeff_def (α : ℂ) (m : ℕ) :
    coherentCoeff α m =
      Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * α ^ m /
        ((Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) := by rfl

/-- `⟪|m⟩, |α⟩⟫ = C_m(α)`. -/
@[simp] theorem inner_fockState_coherentState (α : ℂ) (m : ℕ) :
    ⟪fockState m, coherentState α⟫_ℂ = coherentCoeff α m := by
  rw [fockState_def, inner_sectorIncl_left, coherentState_def, lp.coeFn_smul, Pi.smul_apply,
    expVec_apply, inner_smul_right, inner_smul_right]
  have hpow : symPow m α = (α ^ m) • symPow m (1 : ℂ) := by
    rw [← symPow_smul, smul_eq_mul, mul_one]
  rw [hpow, inner_smul_right, inner_symPow, show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 by simp,
    one_pow, mul_one, coherentCoeff_def, div_eq_mul_inv]
  push_cast; ring

/-- Fock-state expansion $|\alpha\rangle = \sum_{m=0}^\infty C_m(\alpha) |m\rangle$. -/
theorem hasSum_coherentState (α : ℂ) :
    HasSum (fun m : ℕ ↦ coherentCoeff α m • fockState m) (coherentState α) :=
  (hasSum_fockBasis (coherentState α)).congr_fun fun m ↦ by
    rw [inner_fockState_coherentState]

/-- Every Glauber coherent state lies in `numOp.domain`. -/
theorem coherentState_mem_numOp_domain (α : ℂ) : coherentState α ∈ numOp.domain := by
  rw [coherentState_def]
  exact numOp.domain.smul_mem _ (expVec_mem_numberOp_domain α)

/-- Every Glauber coherent state lies in `annihil.domain`. -/
theorem coherentState_mem_annihil_domain (α : ℂ) : coherentState α ∈ annihil.domain :=
  numOp_domain_le_annihil_domain (coherentState_mem_numOp_domain α)

/-- Eigenvalue equation $a^- |\alpha\rangle = \alpha |\alpha\rangle$. -/
@[simp] theorem annihil_coherentState (α : ℂ) :
    annihil ⟨coherentState α, coherentState_mem_annihil_domain α⟩ = α • coherentState α := by
  have heq : (⟨coherentState α, coherentState_mem_annihil_domain α⟩ : annihil.domain) =
      Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) •
        ⟨expVec α, expVec_mem_numberOpSqrt_domain α⟩ := Subtype.ext (coherentState_def α)
  rw [heq, annihil.map_smul]
  change Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) •
    annihilOp (1 : ℂ) ⟨expVec α, expVec_mem_numberOpSqrt_domain α⟩ = _
  rw [annihilOp_expVec]
  have h1a : ⟪(1 : ℂ), α⟫_ℂ = α := by simp
  rw [h1a, smul_comm, ← coherentState_def]

/-- Normalization $\sum_{m=0}^\infty |C_m(\alpha)|^2 = 1$. -/
theorem hasSum_norm_sq_coherentCoeff (α : ℂ) :
    HasSum (fun m : ℕ ↦ ‖coherentCoeff α m‖ ^ 2) 1 := by
  have hs := hasSum_norm_sq_fockBasis (coherentState α)
  rw [norm_coherentState, one_pow] at hs
  exact hs.congr_fun fun m ↦ by rw [inner_fockState_coherentState]

/-- Mean photon number $\langle \alpha | N | \alpha \rangle = |\alpha|^2$. -/
theorem inner_coherentState_numOp (α : ℂ) :
    ⟪coherentState α, numOp ⟨coherentState α, coherentState_mem_numOp_domain α⟩⟫_ℂ =
      ((‖α‖ ^ 2 : ℝ) : ℂ) := by
  have hca := create_annihil_eq_numOp (coherentState_mem_numOp_domain α)
  calc ⟪coherentState α, numOp ⟨coherentState α, coherentState_mem_numOp_domain α⟩⟫_ℂ
      = ⟪coherentState α, create ⟨annihil ⟨coherentState α, coherentState_mem_annihil_domain α⟩,
          annihil_mem_annihil_domain (coherentState_mem_numOp_domain α)⟩⟫_ℂ := by rw [← hca]
    _ = ⟪annihil ⟨coherentState α, coherentState_mem_annihil_domain α⟩,
          annihil ⟨coherentState α, coherentState_mem_annihil_domain α⟩⟫_ℂ :=
        (inner_annihilOp_eq_inner_createOp (1 : ℂ)
          ⟨coherentState α, coherentState_mem_annihil_domain α⟩
          ⟨annihil ⟨coherentState α, coherentState_mem_annihil_domain α⟩,
            annihil_mem_annihil_domain (coherentState_mem_numOp_domain α)⟩).symm
    _ = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [annihil_coherentState, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, norm_coherentState]
        simp [Complex.conj_mul', Complex.ofReal_pow]

/-! ### 4. Atom-Field Hilbert Space $\mathbb{C}^2 \otimes \mathcal{F}$ and Spin-Field Operators -/

/-- The Jaynes-Cummings Hilbert space $\mathbb{C}^2 \otimes \mathcal{F}$, realized as the
$\ell^2$-product `WithLp 2 (SymFock ℂ × SymFock ℂ)` of excited and ground field components. -/
abbrev JCHilbert : Type := WithLp 2 (SymFock ℂ × SymFock ℂ)

/-- Construct a spinor state in `JCHilbert` from excited and ground field components. -/
@[expose] def jcMk (u v : SymFock ℂ) : JCHilbert := WithLp.toLp 2 (u, v)

theorem jcMk_fst (u v : SymFock ℂ) : (WithLp.ofLp (jcMk u v)).1 = u := by rfl
theorem jcMk_snd (u v : SymFock ℂ) : (WithLp.ofLp (jcMk u v)).2 = v := by rfl
@[simp] theorem jcMk_add (u₁ v₁ u₂ v₂ : SymFock ℂ) :
    jcMk u₁ v₁ + jcMk u₂ v₂ = jcMk (u₁ + u₂) (v₁ + v₂) := by rfl
@[simp] theorem jcMk_smul (c : ℂ) (u v : SymFock ℂ) :
    c • jcMk u v = jcMk (c • u) (c • v) := by rfl
@[simp] theorem jcMk_zero : jcMk 0 0 = 0 := by rfl

/-- Componentwise extensionality for `JCHilbert`. -/
theorem jcHilbert_ext {ψ φ : JCHilbert}
    (hfst : (WithLp.ofLp ψ).1 = (WithLp.ofLp φ).1)
    (hsnd : (WithLp.ofLp ψ).2 = (WithLp.ofLp φ).2) : ψ = φ :=
  WithLp.equiv 2 (SymFock ℂ × SymFock ℂ) |>.injective (Prod.ext hfst hsnd)

/-- Inner product on `JCHilbert` splits as the sum of excited and ground field inner products. -/
theorem inner_jcMk (u₁ v₁ u₂ v₂ : SymFock ℂ) :
    ⟪jcMk u₁ v₁, jcMk u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ + ⟪v₁, v₂⟫_ℂ := by rfl

/-- Squared Hilbert-space norm on `JCHilbert`: `‖jcMk u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`. -/
theorem norm_sq_jcMk (u v : SymFock ℂ) :
    ‖jcMk u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_jcMk, Complex.add_re]; rfl

/-- Excited-atom photon state $|e\rangle \otimes |n\rangle = (\psi_n, 0)^T$. -/
@[expose] def ketExcited (n : ℕ) : JCHilbert := jcMk (fockState n) 0

/-- Ground-atom photon state $|g\rangle \otimes |n\rangle = (0, \psi_n)^T$. -/
@[expose] def ketGround (n : ℕ) : JCHilbert := jcMk 0 (fockState n)

theorem ketExcited_def (n : ℕ) : ketExcited n = jcMk (fockState n) 0 := by rfl
theorem ketGround_def (n : ℕ) : ketGround n = jcMk 0 (fockState n) := by rfl

/-- Orthonormality inner product between excited-atom Fock states. -/
theorem inner_ketExcited_ketExcited (m n : ℕ) :
    ⟪ketExcited m, ketExcited n⟫_ℂ = if m = n then 1 else 0 := by
  rw [ketExcited_def, ketExcited_def, inner_jcMk, inner_zero_left, add_zero, inner_fockState]

/-- Orthonormality inner product between ground-atom Fock states. -/
theorem inner_ketGround_ketGround (m n : ℕ) :
    ⟪ketGround m, ketGround n⟫_ℂ = if m = n then 1 else 0 := by
  rw [ketGround_def, ketGround_def, inner_jcMk, inner_zero_left, zero_add, inner_fockState]

/-- Mutual orthogonality between excited-atom and ground-atom Fock states. -/
theorem inner_ketExcited_ketGround (m n : ℕ) :
    ⟪ketExcited m, ketGround n⟫_ℂ = 0 := by
  rw [ketExcited_def, ketGround_def, inner_jcMk, inner_zero_right, inner_zero_left, add_zero]

/-- Mutual orthogonality between ground-atom and excited-atom Fock states. -/
theorem inner_ketGround_ketExcited (m n : ℕ) :
    ⟪ketGround m, ketExcited n⟫_ℂ = 0 := by
  rw [ketExcited_def, ketGround_def, inner_jcMk, inner_zero_left, inner_zero_right, add_zero]

/-- Unit normalization `‖ketExcited n‖ = 1`. -/
@[simp] theorem norm_ketExcited (n : ℕ) : ‖ketExcited n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ketExcited_def, norm_sq_jcMk,
    norm_fockState, norm_zero, zero_pow two_ne_zero, add_zero, one_pow]

/-- Unit normalization `‖ketGround n‖ = 1`. -/
@[simp] theorem norm_ketGround (n : ℕ) : ‖ketGround n‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ketGround_def, norm_sq_jcMk,
    norm_fockState, norm_zero, zero_pow two_ne_zero, zero_add, one_pow]

/-- Action of a $2 \times 2$ complex matrix on `JCHilbert = ℂ² ⊗ SymFock ℂ`. -/
def spinMatrixOp (M : Matrix (Fin 2) (Fin 2) ℂ) : JCHilbert →L[ℂ] JCHilbert :=
  let fstL := WithLp.fstL 2 ℂ (SymFock ℂ) (SymFock ℂ)
  let sndL := WithLp.sndL 2 ℂ (SymFock ℂ) (SymFock ℂ)
  let inlL : SymFock ℂ →L[ℂ] JCHilbert :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (SymFock ℂ) (SymFock ℂ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ (SymFock ℂ) (SymFock ℂ)
  let inrL : SymFock ℂ →L[ℂ] JCHilbert :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (SymFock ℂ) (SymFock ℂ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ (SymFock ℂ) (SymFock ℂ)
  inlL ∘L (M 0 0 • fstL + M 0 1 • sndL) + inrL ∘L (M 1 0 • fstL + M 1 1 • sndL)

@[simp] theorem spinMatrixOp_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : SymFock ℂ) :
    spinMatrixOp M (jcMk u v) = jcMk (M 0 0 • u + M 0 1 • v) (M 1 0 • u + M 1 1 • v) := by
  unfold spinMatrixOp
  apply jcHilbert_ext <;> simp [jcMk]

/-- Pauli operator on `JCHilbert` induced by `TauCeti.pauli x`. -/
def pauliOp (x : Fin 3 → ℝ) : JCHilbert →L[ℂ] JCHilbert := spinMatrixOp (TauCeti.pauli x)

/-- Atomic Pauli matrix $\sigma_x = \sigma_1$ on `JCHilbert`. -/
def sigmaX : JCHilbert →L[ℂ] JCHilbert := pauliOp ![1, 0, 0]

/-- Atomic Pauli inversion operator $\sigma_3$ on `JCHilbert`. -/
def sigmaZ : JCHilbert →L[ℂ] JCHilbert := pauliOp ![0, 0, 1]

theorem sigmaX_def : sigmaX = pauliOp ![1, 0, 0] := by rfl
theorem sigmaZ_def : sigmaZ = pauliOp ![0, 0, 1] := by rfl

@[simp] theorem pauliOp_apply (x : Fin 3 → ℝ) (u v : SymFock ℂ) :
    pauliOp x (jcMk u v) =
      jcMk
        ((x 2 : ℂ) • u + ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) • v)
        (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) • u - (x 2 : ℂ) • v) := by
  change spinMatrixOp (TauCeti.pauli x) (jcMk u v) = _
  simp only [spinMatrixOp_apply, TauCeti.pauli_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  apply jcHilbert_ext <;> simp [sub_eq_add_neg, neg_smul, mul_comm Complex.I]

@[simp] theorem sigmaX_apply (u v : SymFock ℂ) : sigmaX (jcMk u v) = jcMk v u := by
  rw [sigmaX_def, pauliOp_apply]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp] theorem sigmaZ_apply (u v : SymFock ℂ) : sigmaZ (jcMk u v) = jcMk u (-v) := by
  rw [sigmaZ_def, pauliOp_apply]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Hermiticity (self-adjointness) of `pauliOp x` on `JCHilbert`. -/
theorem isSelfAdjoint_pauliOp (x : Fin 3 → ℝ) : IsSelfAdjoint (pauliOp x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  rcases ψ with ⟨⟨u₁, v₁⟩⟩; rcases φ with ⟨⟨u₂, v₂⟩⟩
  change ⟪pauliOp x (jcMk u₁ v₁), jcMk u₂ v₂⟫_ℂ = ⟪jcMk u₁ v₁, pauliOp x (jcMk u₂ v₂)⟫_ℂ
  simp only [pauliOp_apply, inner_jcMk, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, map_sub, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Hermiticity (self-adjointness) of the atomic inversion operator `sigmaZ` on `JCHilbert`. -/
theorem isSelfAdjoint_sigmaZ : IsSelfAdjoint sigmaZ := isSelfAdjoint_pauliOp ![0, 0, 1]

/-- Diagonal lifting of a partial operator `T : SymFock ℂ →ₗ.[ℂ] SymFock ℂ` to `JCHilbert`. -/
@[expose] def diagFieldOp (T : SymFock ℂ →ₗ.[ℂ] SymFock ℂ) : JCHilbert →ₗ.[ℂ] JCHilbert where
  domain :=
    { carrier := {ψ : JCHilbert | (WithLp.ofLp ψ).1 ∈ T.domain ∧ (WithLp.ofLp ψ).2 ∈ T.domain}
      zero_mem' := ⟨T.domain.zero_mem, T.domain.zero_mem⟩
      add_mem' := fun h₁ h₂ ↦ ⟨T.domain.add_mem h₁.1 h₂.1, T.domain.add_mem h₁.2 h₂.2⟩
      smul_mem' := fun c _ h ↦ ⟨T.domain.smul_mem c h.1, T.domain.smul_mem c h.2⟩ }
  toFun :=
    { toFun := fun ψ ↦ jcMk (T ⟨(WithLp.ofLp (ψ : JCHilbert)).1, ψ.2.1⟩)
        (T ⟨(WithLp.ofLp (ψ : JCHilbert)).2, ψ.2.2⟩)
      map_add' := fun ψ φ ↦ by
        apply jcHilbert_ext
        · change T ⟨_, _⟩ = T _ + T _
          rw [← T.map_add]; rfl
        · change T ⟨_, _⟩ = T _ + T _
          rw [← T.map_add]; rfl
      map_smul' := fun c ψ ↦ by
        apply jcHilbert_ext
        · change T ⟨_, _⟩ = c • T _
          rw [← T.map_smul]; rfl
        · change T ⟨_, _⟩ = c • T _
          rw [← T.map_smul]; rfl }

@[simp] theorem mem_diagFieldOp_domain_iff (T : SymFock ℂ →ₗ.[ℂ] SymFock ℂ) (ψ : JCHilbert) :
    ψ ∈ (diagFieldOp T).domain ↔ (WithLp.ofLp ψ).1 ∈ T.domain ∧ (WithLp.ofLp ψ).2 ∈ T.domain :=
  Iff.rfl

theorem diagFieldOp_apply (T : SymFock ℂ →ₗ.[ℂ] SymFock ℂ) {u v : SymFock ℂ}
    (hu : u ∈ T.domain) (hv : v ∈ T.domain) :
    diagFieldOp T ⟨jcMk u v, ⟨hu, hv⟩⟩ = jcMk (T ⟨u, hu⟩) (T ⟨v, hv⟩) := by rfl

/-- Tensor operator $\sigma_x \otimes a^+$ on `JCHilbert`. -/
@[expose] def spinFlipCreate : JCHilbert →ₗ.[ℂ] JCHilbert where
  domain := (diagFieldOp create).domain
  toFun := sigmaX.toLinearMap.comp (diagFieldOp create).toFun

@[simp] theorem spinFlipCreate_domain : spinFlipCreate.domain = (diagFieldOp create).domain := by
  rfl

theorem spinFlipCreate_apply {u v : SymFock ℂ} (hu : u ∈ create.domain) (hv : v ∈ create.domain) :
    spinFlipCreate ⟨jcMk u v, ⟨hu, hv⟩⟩ = jcMk (create ⟨v, hv⟩) (create ⟨u, hu⟩) := by
  change sigmaX (diagFieldOp create ⟨jcMk u v, ⟨hu, hv⟩⟩) = _
  rw [diagFieldOp_apply, sigmaX_apply]

/-! ### 5. Jaynes-Cummings and $k$-SUSY Partner Hamiltonians -/

/-- Dimensionless detuning parameter $\delta = (\omega_0 - \omega) / (2\omega)$ for atomic
transition frequency $\omega_0$ and radiation frequency $\omega$. -/
def detuning (ω ω₀ : ℝ) : ℝ := (ω₀ - ω) / (2 * ω)

theorem detuning_def (ω ω₀ : ℝ) : detuning ω ω₀ = (ω₀ - ω) / (2 * ω) := by rfl

@[simp] theorem detuning_resonance (ω : ℝ) : detuning ω ω = 0 := by
  rw [detuning_def, sub_self, zero_div]

/-- Canonical domain $\mathcal{D}(N) \times \mathcal{D}(N)$ for the Jaynes-Cummings Hamiltonians. -/
@[expose] def jcDomain : Submodule ℂ JCHilbert := (diagFieldOp numOp).domain

@[simp] theorem mem_jcDomain_iff (ψ : JCHilbert) :
    ψ ∈ jcDomain ↔ (WithLp.ofLp ψ).1 ∈ numOp.domain ∧ (WithLp.ofLp ψ).2 ∈ numOp.domain :=
  Iff.rfl

/-- The Hamiltonian domain `jcDomain` is contained in `(diagFieldOp annihil).domain`. -/
theorem jcDomain_le_annihil_domain : jcDomain ≤ (diagFieldOp annihil).domain := fun _ h ↦
  ⟨numOp_domain_le_annihil_domain h.1, numOp_domain_le_annihil_domain h.2⟩

private noncomputable def annihilCreateLinear : numOp.domain →ₗ[ℂ] SymFock ℂ where
  toFun u := annihil ⟨create ⟨u.1, numOp_domain_le_create_domain u.2⟩,
    createOp_mem_numberOpSqrt_domain (1 : ℂ) u.2⟩
  map_add' u v := by
    have hsub : (⟨create ⟨(u + v).1, numOp_domain_le_create_domain (u + v).2⟩,
        createOp_mem_numberOpSqrt_domain (1 : ℂ) (u + v).2⟩ : annihil.domain) =
        ⟨create ⟨u.1, numOp_domain_le_create_domain u.2⟩,
          createOp_mem_numberOpSqrt_domain (1 : ℂ) u.2⟩ +
        ⟨create ⟨v.1, numOp_domain_le_create_domain v.2⟩,
          createOp_mem_numberOpSqrt_domain (1 : ℂ) v.2⟩ := by
      apply Subtype.ext
      change create (⟨u.1, numOp_domain_le_create_domain u.2⟩ +
        ⟨v.1, numOp_domain_le_create_domain v.2⟩) = _
      exact create.map_add _ _
    rw [hsub, annihil.map_add]
  map_smul' c u := by
    have hsub : (⟨create ⟨(c • u).1, numOp_domain_le_create_domain (c • u).2⟩,
        createOp_mem_numberOpSqrt_domain (1 : ℂ) (c • u).2⟩ : annihil.domain) =
        c • ⟨create ⟨u.1, numOp_domain_le_create_domain u.2⟩,
          createOp_mem_numberOpSqrt_domain (1 : ℂ) u.2⟩ := by
      apply Subtype.ext
      change create (c • ⟨u.1, numOp_domain_le_create_domain u.2⟩) = _
      exact create.map_smul _ _
    rw [hsub, annihil.map_smul, RingHom.id_apply]

private noncomputable def jcFstProj : jcDomain →ₗ[ℂ] numOp.domain where
  toFun ψ := ⟨(WithLp.ofLp (ψ : JCHilbert)).1, ψ.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def jcSndProj : jcDomain →ₗ[ℂ] numOp.domain where
  toFun ψ := ⟨(WithLp.ofLp (ψ : JCHilbert)).2, ψ.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def jcFstAnnihil : jcDomain →ₗ[ℂ] annihil.domain where
  toFun ψ := ⟨(WithLp.ofLp (ψ : JCHilbert)).1, numOp_domain_le_annihil_domain ψ.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def jcSndAnnihil : jcDomain →ₗ[ℂ] annihil.domain where
  toFun ψ := ⟨(WithLp.ofLp (ψ : JCHilbert)).2, numOp_domain_le_annihil_domain ψ.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def jcMkLinear :
    (jcDomain →ₗ[ℂ] SymFock ℂ) → (jcDomain →ₗ[ℂ] SymFock ℂ) → (jcDomain →ₗ[ℂ] JCHilbert) :=
  fun f g ↦
    { toFun := fun ψ ↦ jcMk (f ψ) (g ψ)
      map_add' := fun ψ φ ↦ by rw [f.map_add, g.map_add, jcMk_add]
      map_smul' := fun c ψ ↦ by rw [f.map_smul, g.map_smul, jcMk_smul, RingHom.id_apply] }

/-- Block spin-field operator map on `jcDomain` with diagonal detuning shifts `a`, `b` and
coupling `lam`, used to construct the Jaynes-Cummings and $k$-SUSY partner Hamiltonians. -/
def jcBlockToFun (a b lam : ℂ) : jcDomain →ₗ[ℂ] JCHilbert :=
  let topMap : jcDomain →ₗ[ℂ] SymFock ℂ :=
    annihilCreateLinear.comp jcFstProj +
      a • (numOp.domain.subtype.comp jcFstProj) +
      lam • (annihil.toFun.comp jcSndAnnihil)
  let botMap : jcDomain →ₗ[ℂ] SymFock ℂ :=
    lam • (create.toFun.comp jcFstAnnihil) +
      numOp.toFun.comp jcSndProj +
      b • (numOp.domain.subtype.comp jcSndProj)
  jcMkLinear topMap botMap

private lemma jcBlockToFun_apply (a b lam : ℂ) {u v : SymFock ℂ}
    (hu : u ∈ numOp.domain) (hv : v ∈ numOp.domain) :
    jcBlockToFun a b lam ⟨jcMk u v, ⟨hu, hv⟩⟩ =
      jcMk
        (numOp ⟨u, hu⟩ + u + a • u + lam • annihil ⟨v, numOp_domain_le_annihil_domain hv⟩)
        (lam • create ⟨u, numOp_domain_le_create_domain hu⟩ + numOp ⟨v, hv⟩ + b • v) := by
  change jcMk
    (annihil ⟨create ⟨u, numOp_domain_le_create_domain hu⟩,
        createOp_mem_numberOpSqrt_domain (1 : ℂ) hu⟩ + a • u +
      lam • annihil ⟨v, numOp_domain_le_annihil_domain hv⟩)
    (lam • create ⟨u, numOp_domain_le_create_domain hu⟩ + numOp ⟨v, hv⟩ + b • v) = _
  rw [annihil_create_eq_numOp_add_one hu]

/-- The $k$-SUSY partner Jaynes-Cummings Hamiltonian $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$
defined on `jcDomain` for $0 \le \delta^2 + k\lambda^2$:
$$H_{\mathrm{JC}}^{(k)} = \begin{pmatrix}
  a^- a^+ + k + \sqrt{\delta^2 + k\lambda^2} & \lambda a^- \\
  \lambda a^+ & a^+ a^- + k - \sqrt{\delta^2 + k\lambda^2}
\end{pmatrix}.$$ -/
@[expose] def jcPartnerHamiltonian (k : ℤ) (δ lam : ℝ) (_hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    JCHilbert →ₗ.[ℂ] JCHilbert where
  domain := jcDomain
  toFun := jcBlockToFun
    ((k : ℂ) + ((Real.sqrt (δ ^ 2 + k * lam ^ 2) : ℝ) : ℂ))
    ((k : ℂ) - ((Real.sqrt (δ ^ 2 + k * lam ^ 2) : ℝ) : ℂ))
    (lam : ℂ)

@[simp] theorem jcPartnerHamiltonian_domain (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    (jcPartnerHamiltonian k δ lam hcond).domain = jcDomain := by rfl

theorem jcPartnerHamiltonian_apply (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    {u v : SymFock ℂ} (hu : u ∈ numOp.domain) (hv : v ∈ numOp.domain) :
    jcPartnerHamiltonian k δ lam hcond ⟨jcMk u v, ⟨hu, hv⟩⟩ =
      jcMk
        (numOp ⟨u, hu⟩ + u +
          ((k + Real.sqrt (δ ^ 2 + k * lam ^ 2) : ℝ) : ℂ) • u +
          (lam : ℂ) • annihil ⟨v, numOp_domain_le_annihil_domain hv⟩)
        ((lam : ℂ) • create ⟨u, numOp_domain_le_create_domain hu⟩ +
          numOp ⟨v, hv⟩ + ((k - Real.sqrt (δ ^ 2 + k * lam ^ 2) : ℝ) : ℂ) • v) := by
  change jcBlockToFun _ _ _ ⟨jcMk u v, ⟨hu, hv⟩⟩ = _
  rw [jcBlockToFun_apply]
  congr 1 <;> push_cast <;> rfl

/-- The Jaynes-Cummings Hamiltonian $H_{\mathrm{JC}}(\delta, \lambda)$ for arbitrary real
detuning $\delta \in \mathbb{R}$ and coupling $\lambda \in \mathbb{R}$. -/
@[expose] def jcHamiltonian (δ lam : ℝ) : JCHilbert →ₗ.[ℂ] JCHilbert where
  domain := jcDomain
  toFun := jcBlockToFun (δ : ℂ) (-(δ : ℂ)) (lam : ℂ)

@[simp] theorem jcHamiltonian_domain (δ lam : ℝ) :
    (jcHamiltonian δ lam).domain = jcDomain := by rfl

theorem jcHamiltonian_apply (δ lam : ℝ) {u v : SymFock ℂ}
    (hu : u ∈ numOp.domain) (hv : v ∈ numOp.domain) :
    jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩ =
      jcMk
        (numOp ⟨u, hu⟩ + u + (δ : ℂ) • u +
          (lam : ℂ) • annihil ⟨v, numOp_domain_le_annihil_domain hv⟩)
        ((lam : ℂ) • create ⟨u, numOp_domain_le_create_domain hu⟩ +
          numOp ⟨v, hv⟩ - (δ : ℂ) • v) := by
  change jcBlockToFun _ _ _ ⟨jcMk u v, ⟨hu, hv⟩⟩ = _
  rw [jcBlockToFun_apply, neg_smul, ← sub_eq_add_neg]

/-- Relating $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$ and $H_{\mathrm{JC}}(\delta_k, \lambda) + k$:
for every `ψ ∈ jcDomain`, `H_JC^(k)(δ, λ) ψ = H_JC(√(δ²+kλ²), λ) ψ + k • ψ`. -/
theorem jcPartnerHamiltonian_eq_jcHamiltonian_add (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (ψ : jcDomain) :
    jcPartnerHamiltonian k δ lam hcond ψ =
      jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam ψ + (k : ℂ) • (ψ : JCHilbert) := by
  rcases ψ with ⟨ψ, hψ⟩
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu : u ∈ numOp.domain := hψ.1
  have hv : v ∈ numOp.domain := hψ.2
  change jcPartnerHamiltonian k δ lam hcond ⟨jcMk u v, ⟨hu, hv⟩⟩ =
    jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam ⟨jcMk u v, ⟨hu, hv⟩⟩ +
      (k : ℂ) • jcMk u v
  rw [jcPartnerHamiltonian_apply k δ lam hcond hu hv, jcHamiltonian_apply _ lam hu hv]
  apply jcHilbert_ext
  · change numOp ⟨u, hu⟩ + u + _ • u + _ = numOp ⟨u, hu⟩ + u + _ • u + _ + (k : ℂ) • u
    push_cast; module
  · change _ + numOp ⟨v, hv⟩ + _ • v = _ + numOp ⟨v, hv⟩ - _ • v + (k : ℂ) • v
    push_cast; module

/-- For $\delta \ge 0$, the $k=0$ partner $H_{\mathrm{JC}}^{(0)}(\delta, \lambda)$ equals
$H_{\mathrm{JC}}(\delta, \lambda)$. -/
theorem jcPartnerHamiltonian_zero {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    jcPartnerHamiltonian 0 δ lam (by simp [sq_nonneg]) = jcHamiltonian δ lam := by
  refine LinearPMap.ext (by simp) fun ψ h₁ _ ↦ ?_
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu : u ∈ numOp.domain := h₁.1
  have hv : v ∈ numOp.domain := h₁.2
  change jcPartnerHamiltonian 0 δ lam (by simp [sq_nonneg]) ⟨jcMk u v, ⟨hu, hv⟩⟩ =
    jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩
  rw [jcPartnerHamiltonian_apply 0 δ lam (by simp [sq_nonneg]) hu hv,
    jcHamiltonian_apply δ lam hu hv]
  simp [Real.sqrt_sq hδ, sub_eq_add_neg]

/-- The excitation number operator $N_{\mathrm{e}} = \mathrm{diag}(a^- a^+, a^+ a^-)$ defined on
`jcDomain`. -/
@[expose] def excitationNumber : JCHilbert →ₗ.[ℂ] JCHilbert where
  domain := jcDomain
  toFun := jcBlockToFun 0 0 0

@[simp] theorem excitationNumber_domain : excitationNumber.domain = jcDomain := by rfl

/-- Explicit block action of $N_{\mathrm{e}} = \mathrm{diag}(N + 1, N)$ on `jcDomain`. -/
theorem excitationNumber_apply {u v : SymFock ℂ}
    (hu : u ∈ numOp.domain) (hv : v ∈ numOp.domain) :
    excitationNumber ⟨jcMk u v, ⟨hu, hv⟩⟩ = jcMk (numOp ⟨u, hu⟩ + u) (numOp ⟨v, hv⟩) := by
  change jcBlockToFun 0 0 0 ⟨jcMk u v, ⟨hu, hv⟩⟩ = _
  rw [jcBlockToFun_apply 0 0 0 hu hv]
  simp only [zero_smul, add_zero, zero_add]

/-- Ladder-operator form $N_{\mathrm{e}} = \mathrm{diag}(a^- a^+, a^+ a^-)$ on `jcDomain`. -/
theorem excitationNumber_apply_eq_ladder {u v : SymFock ℂ}
    (hu : u ∈ numOp.domain) (hv : v ∈ numOp.domain) :
    excitationNumber ⟨jcMk u v, ⟨hu, hv⟩⟩ =
      jcMk
        (annihil ⟨create ⟨u, numOp_domain_le_create_domain hu⟩,
          create_mem_annihil_domain hu⟩)
        (create ⟨annihil ⟨v, numOp_domain_le_annihil_domain hv⟩,
          annihil_mem_annihil_domain hv⟩) := by
  rw [excitationNumber_apply hu hv, annihil_create_eq_numOp_add_one hu,
    create_annihil_eq_numOp hv]

end Papers.arxiv_2512_12647

end

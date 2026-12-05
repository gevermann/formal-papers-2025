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

public import Papers.arxiv_2512_12647.SpectrumSUSY

/-!
# Excitation Number Symmetry and Eigenspaces $V_n$

Formalization of the excitation-number symmetry operator $N_{\mathrm{e}}$, its commutation
with the Jaynes-Cummings Hamiltonian $H_{\mathrm{JC}}$, and its spectral characterization via
the eigenspaces $V_n$ from Section 2.1 (Eqs. 2.6--2.7) of `arXiv:2512.12647v3`
(`26_JCarxiv_revised2.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_12647.excitationNumber_isFormalAdjoint`: formal self-adjointness of
  $N_{\mathrm{e}}$ on `jcDomain`.
* `Papers.arxiv_2512_12647.excitationNumber_eq_smul_of_mem_vnSubspace`,
  `Papers.arxiv_2512_12647.mem_vnSubspace_iff_excitationNumber`: exact eigenvalue action and
  eigenspace equivalence $\psi \in V_n \iff N_{\mathrm{e}} \psi = n \psi$.
* `Papers.arxiv_2512_12647.excitationNumber_eigval_mem_nat`,
  `Papers.arxiv_2512_12647.excitationNumber_eigpair_nonempty`: point spectrum
  $\sigma_{\mathrm{p}}(N_{\mathrm{e}}) = \mathbb{N}$.
* `Papers.arxiv_2512_12647.excitationNumber_jcHamiltonian_comm_vnSubspace`,
  `Papers.arxiv_2512_12647.excitationNumber_jcHamiltonian_comm`: commutation
  $[N_{\mathrm{e}}, H_{\mathrm{JC}}(\Delta, \lambda)] = 0$ on $V_n$ and on the joint domain.
* `Papers.arxiv_2512_12647.finrank_vnSubspace_zero`,
  `Papers.arxiv_2512_12647.finrank_vnSubspace_succ`,
  `Papers.arxiv_2512_12647.finrank_vnSubspace_ne_zero`: exact eigenspace dimensions
  $\dim V_0 = 1$ and $\dim V_n = 2$ for $n \ne 0$.

## Source correspondence

Corresponds to `26_JCarxiv_revised2.tex`, Section 2.1,
Eq. (2.6) and Eq. (2.7).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_12647

open Complex Filter Set Submodule SymmetricFock PaperLib.SymmetricFock
open scoped InnerProductSpace LinearPMap

/-! ### 1. Formal Self-Adjointness of $N_{\mathrm{e}}$ -/

private lemma numOp_isSymmetric {x y : SymFock ℂ} (hx : x ∈ numOp.domain) (hy : y ∈ numOp.domain) :
    ⟪numOp ⟨x, hx⟩, y⟫_ℂ = ⟪x, numOp ⟨y, hy⟩⟫_ℂ := by
  rw [← create_annihil_eq_numOp hx, ← create_annihil_eq_numOp hy]
  calc ⟪create ⟨annihil ⟨x, numOp_domain_le_annihil_domain hx⟩,
          annihil_mem_annihil_domain hx⟩, y⟫_ℂ
      = ⟪annihil ⟨x, numOp_domain_le_annihil_domain hx⟩,
          annihil ⟨y, numOp_domain_le_annihil_domain hy⟩⟫_ℂ :=
        createOp_isFormalAdjoint_annihilOp (1 : ℂ)
          ⟨annihil ⟨x, numOp_domain_le_annihil_domain hx⟩, annihil_mem_annihil_domain hx⟩
          ⟨y, numOp_domain_le_annihil_domain hy⟩
    _ = ⟪x, create ⟨annihil ⟨y, numOp_domain_le_annihil_domain hy⟩,
          annihil_mem_annihil_domain hy⟩⟫_ℂ :=
        inner_annihil_eq_inner_create
          ⟨x, numOp_domain_le_annihil_domain hx⟩
          ⟨annihil ⟨y, numOp_domain_le_annihil_domain hy⟩, annihil_mem_annihil_domain hy⟩

/-- Formal self-adjointness of the excitation number operator $N_{\mathrm{e}}$ on `jcDomain`. -/
theorem excitationNumber_isFormalAdjoint :
    excitationNumber.IsFormalAdjoint excitationNumber := by
  intro ψ φ
  rcases ψ with ⟨ψ, hψ⟩; rcases φ with ⟨φ, hφ⟩
  obtain ⟨⟨u₁, v₁⟩⟩ := ψ; obtain ⟨⟨u₂, v₂⟩⟩ := φ
  have hu₁ : u₁ ∈ numOp.domain := hψ.1; have hv₁ : v₁ ∈ numOp.domain := hψ.2
  have hu₂ : u₂ ∈ numOp.domain := hφ.1; have hv₂ : v₂ ∈ numOp.domain := hφ.2
  change ⟪excitationNumber ⟨jcMk u₁ v₁, ⟨hu₁, hv₁⟩⟩, jcMk u₂ v₂⟫_ℂ =
    ⟪jcMk u₁ v₁, excitationNumber ⟨jcMk u₂ v₂, ⟨hu₂, hv₂⟩⟩⟫_ℂ
  rw [excitationNumber_apply hu₁ hv₁, excitationNumber_apply hu₂ hv₂, inner_jcMk, inner_jcMk,
    inner_add_left, inner_add_right, numOp_isSymmetric hu₁ hu₂, numOp_isSymmetric hv₁ hv₂]

/-! ### 2. Eigenspace Characterization $V_n$ and Spectrum $\mathbb{N}$ -/

/-- Every excited-atom Fock state $|e\rangle \otimes |n\rangle$ belongs to $V_{n+1}$. -/
theorem ketExcited_mem_vnSubspace (n : ℕ) : ketExcited n ∈ vnSubspace (n + 1) := by
  rw [mem_vnSubspace_succ_iff]
  exact ⟨1, 0, by simp [ketExcited_def]⟩

/-- Every ground-atom Fock state $|g\rangle \otimes |n\rangle$ belongs to $V_n$. -/
theorem ketGround_mem_vnSubspace (n : ℕ) : ketGround n ∈ vnSubspace n := by
  cases n with
  | zero =>
    rw [mem_vnSubspace_zero_iff]
    exact ⟨1, by simp⟩
  | succ m =>
    rw [mem_vnSubspace_succ_iff]
    exact ⟨0, 1, by simp [ketGround_def]⟩

/-- Eigenvalue action $N_{\mathrm{e}} (|e\rangle \otimes |n\rangle) =
(n + 1)(|e\rangle \otimes |n\rangle)$. -/
theorem excitationNumber_ketExcited (n : ℕ) :
    excitationNumber
        ⟨ketExcited n, vnSubspace_le_jcDomain (n + 1) (ketExcited_mem_vnSubspace n)⟩ =
      ((n + 1 : ℕ) : ℂ) • ketExcited n := by
  change excitationNumber
    ⟨jcMk (fockState n) 0, ⟨fockState_mem_numOp_domain n, numOp.domain.zero_mem⟩⟩ = _
  rw [excitationNumber_apply (fockState_mem_numOp_domain n) numOp.domain.zero_mem,
    numOp_fockState n, show numOp ⟨0, numOp.domain.zero_mem⟩ = 0 from numOp.map_zero]
  apply jcHilbert_ext
  · change (n : ℂ) • fockState n + fockState n = ((n + 1 : ℕ) : ℂ) • fockState n
    push_cast; module
  · change (0 : SymFock ℂ) = ((n + 1 : ℕ) : ℂ) • (0 : SymFock ℂ)
    simp

/-- Eigenvalue action $N_{\mathrm{e}} (|g\rangle \otimes |n\rangle) =
n(|g\rangle \otimes |n\rangle)$. -/
theorem excitationNumber_ketGround (n : ℕ) :
    excitationNumber
        ⟨ketGround n, vnSubspace_le_jcDomain n (ketGround_mem_vnSubspace n)⟩ =
      (n : ℂ) • ketGround n := by
  change excitationNumber
    ⟨jcMk 0 (fockState n), ⟨numOp.domain.zero_mem, fockState_mem_numOp_domain n⟩⟩ = _
  rw [excitationNumber_apply numOp.domain.zero_mem (fockState_mem_numOp_domain n),
    show numOp ⟨0, numOp.domain.zero_mem⟩ = 0 from numOp.map_zero,
    add_zero, numOp_fockState n]
  apply jcHilbert_ext <;> simp [ketGround_def]

/-- Every vector in $V_n$ is an eigenvector of $N_{\mathrm{e}}$ with eigenvalue $n$. -/
theorem excitationNumber_eq_smul_of_mem_vnSubspace {n : ℕ} {ψ : JCHilbert}
    (hψ : ψ ∈ vnSubspace n) :
    excitationNumber ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ = (n : ℂ) • ψ := by
  cases n with
  | zero =>
    obtain ⟨c, rfl⟩ := (mem_vnSubspace_zero_iff ψ).mp hψ
    have hsub :
        (⟨c • ketGround 0, vnSubspace_le_jcDomain 0 hψ⟩ : excitationNumber.domain) =
          c • ⟨ketGround 0, vnSubspace_le_jcDomain 0 (ketGround_mem_vnSubspace 0)⟩ := rfl
    rw [hsub, excitationNumber.map_smul, excitationNumber_ketGround 0]
    simp only [Nat.cast_zero, zero_smul, smul_zero]
  | succ m =>
    obtain ⟨c₁, c₂, rfl⟩ := (mem_vnSubspace_succ_iff m ψ).mp hψ
    have hu : c₁ • fockState m ∈ numOp.domain :=
      numOp.domain.smul_mem c₁ (fockState_mem_numOp_domain m)
    have hv : c₂ • fockState (m + 1) ∈ numOp.domain :=
      numOp.domain.smul_mem c₂ (fockState_mem_numOp_domain (m + 1))
    change excitationNumber ⟨jcMk (c₁ • fockState m) (c₂ • fockState (m + 1)), ⟨hu, hv⟩⟩ = _
    rw [excitationNumber_apply hu hv]
    have hnu : numOp ⟨c₁ • fockState m, hu⟩ = c₁ • ((m : ℂ) • fockState m) := by
      have hsub : (⟨c₁ • fockState m, hu⟩ : numOp.domain) =
          c₁ • ⟨fockState m, fockState_mem_numOp_domain m⟩ := rfl
      rw [hsub, numOp.map_smul, numOp_fockState]
    have hnv : numOp ⟨c₂ • fockState (m + 1), hv⟩ =
        c₂ • (((m + 1 : ℕ) : ℂ) • fockState (m + 1)) := by
      have hsub : (⟨c₂ • fockState (m + 1), hv⟩ : numOp.domain) =
          c₂ • ⟨fockState (m + 1), fockState_mem_numOp_domain (m + 1)⟩ := rfl
      rw [hsub, numOp.map_smul, numOp_fockState]
    rw [hnu, hnv, jcMk_smul]
    apply jcHilbert_ext
    · change c₁ • ((m : ℂ) • fockState m) + c₁ • fockState m =
        ((m + 1 : ℕ) : ℂ) • (c₁ • fockState m)
      push_cast; module
    · change c₂ • (((m + 1 : ℕ) : ℂ) • fockState (m + 1)) =
        ((m + 1 : ℕ) : ℂ) • (c₂ • fockState (m + 1))
      module

/-- Every subspace `vnSubspace n` is invariant under $N_{\mathrm{e}}$. -/
theorem excitationNumber_mem_vnSubspace (n : ℕ) {ψ : JCHilbert} (hψ : ψ ∈ vnSubspace n) :
    excitationNumber ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ ∈ vnSubspace n := by
  rw [excitationNumber_eq_smul_of_mem_vnSubspace hψ]
  exact (vnSubspace n).smul_mem (n : ℂ) hψ

private lemma inner_fockState_numOp (m : ℕ) {x : SymFock ℂ} (hx : x ∈ numOp.domain) :
    ⟪fockState m, numOp ⟨x, hx⟩⟫_ℂ = (m : ℂ) * ⟪fockState m, x⟫_ℂ := by
  rw [← numOp_isSymmetric (fockState_mem_numOp_domain m) hx, numOp_fockState, inner_smul_left]
  simp

private lemma symFock_eq_smul_fockState_of_inner {x : SymFock ℂ} {k : ℕ}
    (h : ∀ m : ℕ, m ≠ k → ⟪fockState m, x⟫_ℂ = 0) :
    x = ⟪fockState k, x⟫_ℂ • fockState k := by
  have hs : HasSum (fun m : ℕ ↦ ⟪fockState m, x⟫_ℂ • fockState m)
      (∑ m ∈ ({k} : Finset ℕ), ⟪fockState m, x⟫_ℂ • fockState m) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [h m (by simpa using hm), zero_smul]
  rw [Finset.sum_singleton] at hs
  exact (hasSum_fockBasis x).unique hs

private lemma symFock_eq_zero_of_inner {x : SymFock ℂ}
    (h : ∀ m : ℕ, ⟪fockState m, x⟫_ℂ = 0) : x = 0 := by
  have hs : HasSum (fun m : ℕ ↦ ⟪fockState m, x⟫_ℂ • fockState m) 0 := by
    simp [h, hasSum_zero]
  exact (hasSum_fockBasis x).unique hs

/-- The invariant subspace `vnSubspace n` is the exact $n$-eigenspace of $N_{\mathrm{e}}$ on
`jcDomain`. -/
theorem mem_vnSubspace_iff_excitationNumber (n : ℕ) {ψ : JCHilbert} (hψ : ψ ∈ jcDomain) :
    ψ ∈ vnSubspace n ↔ excitationNumber ⟨ψ, hψ⟩ = (n : ℂ) • ψ := by
  constructor
  · intro hmem
    exact excitationNumber_eq_smul_of_mem_vnSubspace hmem
  · intro heig
    obtain ⟨⟨u, v⟩⟩ := ψ
    have hu : u ∈ numOp.domain := hψ.1
    have hv : v ∈ numOp.domain := hψ.2
    change excitationNumber ⟨jcMk u v, ⟨hu, hv⟩⟩ = (n : ℂ) • jcMk u v at heig
    rw [excitationNumber_apply hu hv, jcMk_smul] at heig
    have hu_eq : numOp ⟨u, hu⟩ + u = (n : ℂ) • u := congrArg (fun φ ↦ (WithLp.ofLp φ).1) heig
    have hv_eq : numOp ⟨v, hv⟩ = (n : ℂ) • v := congrArg (fun φ ↦ (WithLp.ofLp φ).2) heig
    have hu_inner : ∀ m : ℕ, m + 1 ≠ n → ⟪fockState m, u⟫_ℂ = 0 := fun m hm ↦ by
      have h1 : ⟪fockState m, numOp ⟨u, hu⟩ + u⟫_ℂ = ⟪fockState m, (n : ℂ) • u⟫_ℂ := by
        rw [hu_eq]
      rw [inner_add_right, inner_fockState_numOp m hu, inner_smul_right] at h1
      have hdiff : (((m + 1 : ℕ) : ℂ) - (n : ℂ)) * ⟪fockState m, u⟫_ℂ = 0 := by
        push_cast; linear_combination h1
      have hne : (((m + 1 : ℕ) : ℂ) - (n : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne hm)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have hv_inner : ∀ m : ℕ, m ≠ n → ⟪fockState m, v⟫_ℂ = 0 := fun m hm ↦ by
      have h1 : ⟪fockState m, numOp ⟨v, hv⟩⟫_ℂ = ⟪fockState m, (n : ℂ) • v⟫_ℂ := by
        rw [hv_eq]
      rw [inner_fockState_numOp m hv, inner_smul_right] at h1
      have hdiff : ((m : ℂ) - (n : ℂ)) * ⟪fockState m, v⟫_ℂ = 0 := by
        linear_combination h1
      have hne : ((m : ℂ) - (n : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Nat.cast_injective.ne hm)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have hv_eq_smul : v = ⟪fockState n, v⟫_ℂ • fockState n :=
      symFock_eq_smul_fockState_of_inner hv_inner
    cases n with
    | zero =>
      have hu0 : u = 0 := symFock_eq_zero_of_inner fun m ↦ hu_inner m (Nat.succ_ne_zero m)
      change jcMk u v ∈ vnSubspace 0
      rw [hu0, hv_eq_smul, mem_vnSubspace_zero_iff]
      exact ⟨⟪fockState 0, v⟫_ℂ, by simp [ketGround_def]⟩
    | succ k =>
      have hu_eq_smul : u = ⟪fockState k, u⟫_ℂ • fockState k :=
        symFock_eq_smul_fockState_of_inner fun m hm ↦
          hu_inner m (fun h ↦ hm (Nat.succ.inj h))
      change jcMk u v ∈ vnSubspace (k + 1)
      rw [hu_eq_smul, hv_eq_smul, mem_vnSubspace_succ_iff]
      exact ⟨⟪fockState k, u⟫_ℂ, ⟪fockState (k + 1), v⟫_ℂ, rfl⟩

/-- Every eigenvalue of $N_{\mathrm{e}}$ on `jcDomain` is a natural number $n \in \mathbb{N}$. -/
theorem excitationNumber_eigval_mem_nat {μ : ℂ} {ψ : JCHilbert} (hψ : ψ ∈ jcDomain)
    (hne : ψ ≠ 0) (heig : excitationNumber ⟨ψ, hψ⟩ = μ • ψ) :
    ∃ n : ℕ, μ = (n : ℂ) := by
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu : u ∈ numOp.domain := hψ.1
  have hv : v ∈ numOp.domain := hψ.2
  change excitationNumber ⟨jcMk u v, ⟨hu, hv⟩⟩ = μ • jcMk u v at heig
  rw [excitationNumber_apply hu hv, jcMk_smul] at heig
  have hu_eq : numOp ⟨u, hu⟩ + u = μ • u := congrArg (fun φ ↦ (WithLp.ofLp φ).1) heig
  have hv_eq : numOp ⟨v, hv⟩ = μ • v := congrArg (fun φ ↦ (WithLp.ofLp φ).2) heig
  by_cases hu0 : u = 0
  · have hv0 : v ≠ 0 := fun hv0 ↦ hne (by change jcMk u v = 0; rw [hu0, hv0, jcMk_zero])
    have hex : ∃ m : ℕ, ⟪fockState m, v⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (symFock_eq_zero_of_inner hall)
    obtain ⟨m, hm⟩ := hex
    have h1 : ⟪fockState m, numOp ⟨v, hv⟩⟫_ℂ = ⟪fockState m, μ • v⟫_ℂ := by rw [hv_eq]
    rw [inner_fockState_numOp m hv, inner_smul_right] at h1
    exact ⟨m, (mul_right_cancel₀ hm h1).symm⟩
  · have hex : ∃ m : ℕ, ⟪fockState m, u⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (symFock_eq_zero_of_inner hall)
    obtain ⟨m, hm⟩ := hex
    have h1 : ⟪fockState m, numOp ⟨u, hu⟩ + u⟫_ℂ = ⟪fockState m, μ • u⟫_ℂ := by rw [hu_eq]
    rw [inner_add_right, inner_fockState_numOp m hu, inner_smul_right] at h1
    have h2 : (((m + 1 : ℕ) : ℂ) * ⟪fockState m, u⟫_ℂ) = μ * ⟪fockState m, u⟫_ℂ := by
      push_cast; linear_combination h1
    exact ⟨m + 1, (mul_right_cancel₀ hm h2).symm⟩

/-- Every natural number $n \in \mathbb{N}$ is an eigenvalue of $N_{\mathrm{e}}$ on `jcDomain`,
witnessed by $|g\rangle \otimes |n\rangle$. -/
theorem excitationNumber_eigpair_nonempty (n : ℕ) :
    ∃ (ψ : JCHilbert) (hψ : ψ ∈ jcDomain), ψ ≠ 0 ∧ excitationNumber ⟨ψ, hψ⟩ = (n : ℂ) • ψ := by
  refine ⟨ketGround n, vnSubspace_le_jcDomain n (ketGround_mem_vnSubspace n), ?_, ?_⟩
  · intro h0
    have hn : ‖ketGround n‖ = 0 := by rw [h0, norm_zero]
    rw [norm_ketGround] at hn
    exact one_ne_zero hn
  · exact excitationNumber_ketGround n

/-! ### 3. Commutation of $N_{\mathrm{e}}$ and $H_{\mathrm{JC}}(\Delta, \lambda)$ -/

/-- Commutation $[N_{\mathrm{e}}, H_{\mathrm{JC}}(\Delta, \lambda)] = 0$ on every invariant
subspace $V_n$. -/
theorem excitationNumber_jcHamiltonian_comm_vnSubspace (Δ lam : ℝ) (n : ℕ) {ψ : JCHilbert}
    (hψ : ψ ∈ vnSubspace n) :
    excitationNumber
        ⟨jcHamiltonian Δ lam ⟨ψ, vnSubspace_le_jcDomain n hψ⟩,
          vnSubspace_le_jcDomain n (jcHamiltonian_mem_vnSubspace Δ lam n hψ)⟩ =
      jcHamiltonian Δ lam
        ⟨excitationNumber ⟨ψ, vnSubspace_le_jcDomain n hψ⟩,
          vnSubspace_le_jcDomain n (excitationNumber_mem_vnSubspace n hψ)⟩ := by
  have hlhs :
      excitationNumber
          ⟨jcHamiltonian Δ lam ⟨ψ, vnSubspace_le_jcDomain n hψ⟩,
            vnSubspace_le_jcDomain n (jcHamiltonian_mem_vnSubspace Δ lam n hψ)⟩ =
        (n : ℂ) • jcHamiltonian Δ lam ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ :=
    excitationNumber_eq_smul_of_mem_vnSubspace (jcHamiltonian_mem_vnSubspace Δ lam n hψ)
  have hsub :
      (⟨excitationNumber ⟨ψ, vnSubspace_le_jcDomain n hψ⟩,
          vnSubspace_le_jcDomain n (excitationNumber_mem_vnSubspace n hψ)⟩ :
          (jcHamiltonian Δ lam).domain) =
        (n : ℂ) • ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ :=
    Subtype.ext (excitationNumber_eq_smul_of_mem_vnSubspace hψ)
  rw [hlhs, hsub, (jcHamiltonian Δ lam).map_smul]

private lemma inner_comm_of_mem_vnSubspace (Δ lam : ℝ) {k : ℕ} {χ ψ : JCHilbert}
    (hχ : χ ∈ vnSubspace k) (hψ : ψ ∈ jcDomain)
    (hH : jcHamiltonian Δ lam ⟨ψ, hψ⟩ ∈ jcDomain)
    (hN : excitationNumber ⟨ψ, hψ⟩ ∈ jcDomain) :
    ⟪χ, excitationNumber ⟨jcHamiltonian Δ lam ⟨ψ, hψ⟩, hH⟩⟫_ℂ =
      ⟪χ, jcHamiltonian Δ lam ⟨excitationNumber ⟨ψ, hψ⟩, hN⟩⟫_ℂ := by
  have hχd : χ ∈ jcDomain := vnSubspace_le_jcDomain k hχ
  have hNχ : excitationNumber ⟨χ, hχd⟩ ∈ vnSubspace k := excitationNumber_mem_vnSubspace k hχ
  have hHχ : jcHamiltonian Δ lam ⟨χ, hχd⟩ ∈ vnSubspace k :=
    jcHamiltonian_mem_vnSubspace Δ lam k hχ
  calc ⟪χ, excitationNumber ⟨jcHamiltonian Δ lam ⟨ψ, hψ⟩, hH⟩⟫_ℂ
      = ⟪excitationNumber ⟨χ, hχd⟩, jcHamiltonian Δ lam ⟨ψ, hψ⟩⟫_ℂ :=
        (excitationNumber_isFormalAdjoint ⟨χ, hχd⟩ ⟨jcHamiltonian Δ lam ⟨ψ, hψ⟩, hH⟩).symm
    _ = ⟪jcHamiltonian Δ lam ⟨excitationNumber ⟨χ, hχd⟩, vnSubspace_le_jcDomain k hNχ⟩, ψ⟫_ℂ :=
        (jcHamiltonian_isFormalAdjoint Δ lam
          ⟨excitationNumber ⟨χ, hχd⟩, vnSubspace_le_jcDomain k hNχ⟩ ⟨ψ, hψ⟩).symm
    _ = ⟪excitationNumber ⟨jcHamiltonian Δ lam ⟨χ, hχd⟩, vnSubspace_le_jcDomain k hHχ⟩, ψ⟫_ℂ := by
        rw [excitationNumber_jcHamiltonian_comm_vnSubspace Δ lam k hχ]
    _ = ⟪jcHamiltonian Δ lam ⟨χ, hχd⟩, excitationNumber ⟨ψ, hψ⟩⟫_ℂ :=
        excitationNumber_isFormalAdjoint
          ⟨jcHamiltonian Δ lam ⟨χ, hχd⟩, vnSubspace_le_jcDomain k hHχ⟩ ⟨ψ, hψ⟩
    _ = ⟪χ, jcHamiltonian Δ lam ⟨excitationNumber ⟨ψ, hψ⟩, hN⟩⟫_ℂ :=
        jcHamiltonian_isFormalAdjoint Δ lam ⟨χ, hχd⟩ ⟨excitationNumber ⟨ψ, hψ⟩, hN⟩

private lemma jcHilbert_eq_of_inner_ket {φ₁ φ₂ : JCHilbert}
    (hE : ∀ m : ℕ, ⟪ketExcited m, φ₁⟫_ℂ = ⟪ketExcited m, φ₂⟫_ℂ)
    (hG : ∀ m : ℕ, ⟪ketGround m, φ₁⟫_ℂ = ⟪ketGround m, φ₂⟫_ℂ) :
    φ₁ = φ₂ := by
  obtain ⟨⟨u₁, v₁⟩⟩ := φ₁
  obtain ⟨⟨u₂, v₂⟩⟩ := φ₂
  apply jcHilbert_ext
  · apply fockBasis.repr.injective
    refine lp.ext (funext fun m ↦ ?_)
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, coe_fockBasis]
    have hl : ⟪fockState m, u₁⟫_ℂ = ⟪ketExcited m, jcMk u₁ v₁⟫_ℂ := by
      rw [ketExcited_def, inner_jcMk, inner_zero_left, add_zero]
    have hr : ⟪fockState m, u₂⟫_ℂ = ⟪ketExcited m, jcMk u₂ v₂⟫_ℂ := by
      rw [ketExcited_def, inner_jcMk, inner_zero_left, add_zero]
    exact hl.trans ((hE m).trans hr.symm)
  · apply fockBasis.repr.injective
    refine lp.ext (funext fun m ↦ ?_)
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, coe_fockBasis]
    have hl : ⟪fockState m, v₁⟫_ℂ = ⟪ketGround m, jcMk u₁ v₁⟫_ℂ := by
      rw [ketGround_def, inner_jcMk, inner_zero_left, zero_add]
    have hr : ⟪fockState m, v₂⟫_ℂ = ⟪ketGround m, jcMk u₂ v₂⟫_ℂ := by
      rw [ketGround_def, inner_jcMk, inner_zero_left, zero_add]
    exact hl.trans ((hG m).trans hr.symm)

/-- Exact commutation $[N_{\mathrm{e}}, H_{\mathrm{JC}}(\Delta, \lambda)] = 0$ on the common
domain of $N_{\mathrm{e}} H_{\mathrm{JC}}$ and $H_{\mathrm{JC}} N_{\mathrm{e}}$. -/
theorem excitationNumber_jcHamiltonian_comm (Δ lam : ℝ) {ψ : JCHilbert}
    (hψ : ψ ∈ jcDomain) (hH : jcHamiltonian Δ lam ⟨ψ, hψ⟩ ∈ jcDomain)
    (hN : excitationNumber ⟨ψ, hψ⟩ ∈ jcDomain) :
    excitationNumber ⟨jcHamiltonian Δ lam ⟨ψ, hψ⟩, hH⟩ =
      jcHamiltonian Δ lam ⟨excitationNumber ⟨ψ, hψ⟩, hN⟩ :=
  jcHilbert_eq_of_inner_ket
    (fun m ↦ inner_comm_of_mem_vnSubspace Δ lam (ketExcited_mem_vnSubspace m) hψ hH hN)
    (fun m ↦ inner_comm_of_mem_vnSubspace Δ lam (ketGround_mem_vnSubspace m) hψ hH hN)

/-! ### 4. Dimensions of the Eigenspaces $V_n$ -/

/-- $\dim V_0 = 1$. -/
theorem finrank_vnSubspace_zero : Module.finrank ℂ (vnSubspace 0) = 1 := by
  let b : Unit → JCHilbert := fun _ ↦ ketGround 0
  have hb_orth : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro _ _
    dsimp only [b]
    rw [inner_ketGround_ketGround]
    simp
  have hrange : Set.range b = {ketGround 0} := by
    ext x
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨(), rfl⟩
  have hspan : vnSubspace 0 = Submodule.span ℂ (Set.range b) := by
    ext ψ
    rw [hrange, mem_vnSubspace_zero_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [hspan, finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_unit]

/-- $\dim V_{n+1} = 2$ for every $n \in \mathbb{N}$. -/
theorem finrank_vnSubspace_succ (n : ℕ) : Module.finrank ℂ (vnSubspace (n + 1)) = 2 := by
  let b : Bool → JCHilbert := fun t ↦ cond t (ketExcited n) (ketGround (n + 1))
  have hb_orth : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro t₁ t₂
    cases t₁ <;> cases t₂ <;> dsimp only [b]
    · rw [Bool.cond_false, inner_ketGround_ketGround]
      simp
    · rw [Bool.cond_false, Bool.cond_true, inner_ketGround_ketExcited]
      simp
    · rw [Bool.cond_true, Bool.cond_false, inner_ketExcited_ketGround]
      simp
    · rw [Bool.cond_true, inner_ketExcited_ketExcited]
      simp
  have hrange : Set.range b = {ketExcited n, ketGround (n + 1)} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      cases t
      · simp [b]
      · simp [b]
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have hspan : vnSubspace (n + 1) = Submodule.span ℂ (Set.range b) := by
    ext ψ
    rw [hrange, mem_vnSubspace_succ_iff, Submodule.mem_span_pair]
    constructor
    · rintro ⟨c₁, c₂, rfl⟩
      refine ⟨c₁, c₂, ?_⟩
      simp [ketExcited_def, ketGround_def]
    · rintro ⟨c₁, c₂, rfl⟩
      refine ⟨c₁, c₂, ?_⟩
      simp [ketExcited_def, ketGround_def]
  rw [hspan, finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_bool]

/-- $\dim V_n = 2$ for every $n \ne 0$. -/
theorem finrank_vnSubspace_ne_zero {n : ℕ} (hn : n ≠ 0) :
    Module.finrank ℂ (vnSubspace n) = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact finrank_vnSubspace_succ m

end Papers.arxiv_2512_12647

end

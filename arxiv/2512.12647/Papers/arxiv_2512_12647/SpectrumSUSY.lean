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

public import Papers.arxiv_2512_12647.Defs
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Analysis.UnboundedOperator.Multiplication

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spectrum, Self-Adjointness, and SUSY Partner Diagonalization

Formalization of Section 2.1 and the spectral part of Section 2.2 of `arXiv:2512.12647v3`
(`26_JCarxiv_revised2.tex`), establishing the invariant
subspaces $V_n$, dressed eigenstates and eigenvalues, Hilbert-basis diagonalization and
self-adjointness of $H_{\mathrm{JC}}$ and $H_{\mathrm{JC}}^{(k)}$,
the spectral-shift / resonance termination laws, and the $k=1$ shifted partner identity.

## Main declarations

* `Papers.arxiv_2512_12647.vnSubspace`: the invariant Jaynes-Cummings subspaces $V_n$.
* `Papers.arxiv_2512_12647.jcEigval`, `Papers.arxiv_2512_12647.jcEigenvec`,
  `Papers.arxiv_2512_12647.dressedCos`, `Papers.arxiv_2512_12647.dressedSin`,
  `Papers.arxiv_2512_12647.dressedBasis`: eigenvalues, unnormalized eigenstates, mixing angles,
  and complete orthonormal dressed Hilbert basis for $H_{\mathrm{JC}}(\Delta, \lambda)$.
* `Papers.arxiv_2512_12647.jcHamiltonian_eq_unitaryConj_lpDiagonalOp`,
  `Papers.arxiv_2512_12647.isSelfAdjoint_jcHamiltonian`: unitary diagonalization and
  self-adjointness of $H_{\mathrm{JC}}(\Delta, \lambda)$.
* `Papers.arxiv_2512_12647.partnerEigval`, `Papers.arxiv_2512_12647.partnerEigenvec`,
  `Papers.arxiv_2512_12647.partnerBasis`,
  `Papers.arxiv_2512_12647.isSelfAdjoint_jcPartnerHamiltonian`: partner spectrum,
  eigenvectors, and self-adjointness of $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$.
* `Papers.arxiv_2512_12647.hierarchyResonance_minimal`,
  `Papers.arxiv_2512_12647.jcPartnerHamiltonian_resonance`: hierarchy termination at
  resonance and shifted resonant partner identity.

## Source correspondence

Corresponds to `26_JCarxiv_revised2.tex`:
Eqs. (2.7)--(2.10), Eqs. (2.13)--(2.16),
and Eqs. (3.1)--(3.2).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_12647

open Complex Filter Set Submodule SymmetricFock PaperLib.SymmetricFock TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

/-! ### 1. Invariant Subspaces $V_n$, Eigenvalues, Dressed Angles, and Orthonormal Basis -/

/-- Invariant subspace $V_n$ of `JCHilbert`: $V_0 = \mathrm{span}\{|g\rangle \otimes |0\rangle\}$
and $V_{n+1} = \mathrm{span}\{|e\rangle \otimes |n\rangle, |g\rangle \otimes |n+1\rangle\}$. -/
def vnSubspace : ℕ → Submodule ℂ JCHilbert
  | 0 => Submodule.span ℂ {ketGround 0}
  | n + 1 => Submodule.span ℂ {ketExcited n, ketGround (n + 1)}

theorem mem_vnSubspace_zero_iff (ψ : JCHilbert) :
    ψ ∈ vnSubspace 0 ↔ ∃ c : ℂ, ψ = c • ketGround 0 := by
  simp [vnSubspace, Submodule.mem_span_singleton, eq_comm]

theorem mem_vnSubspace_succ_iff (n : ℕ) (ψ : JCHilbert) :
    ψ ∈ vnSubspace (n + 1) ↔
      ∃ c₁ c₂ : ℂ, ψ = jcMk (c₁ • fockState n) (c₂ • fockState (n + 1)) := by
  rw [vnSubspace, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, ?_⟩
    simp [ketExcited_def, ketGround_def]
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, ?_⟩
    simp [ketExcited_def, ketGround_def]

/-- Every invariant subspace `vnSubspace n` is contained in `jcDomain`. -/
theorem vnSubspace_le_jcDomain (n : ℕ) : vnSubspace n ≤ jcDomain := by
  intro ψ hψ
  cases n with
  | zero =>
    rw [mem_vnSubspace_zero_iff] at hψ
    rcases hψ with ⟨c, rfl⟩
    exact jcDomain.smul_mem c ⟨numOp.domain.zero_mem, fockState_mem_numOp_domain 0⟩
  | succ m =>
    rw [mem_vnSubspace_succ_iff] at hψ
    rcases hψ with ⟨c₁, c₂, rfl⟩
    exact ⟨numOp.domain.smul_mem c₁ (fockState_mem_numOp_domain m),
      numOp.domain.smul_mem c₂ (fockState_mem_numOp_domain (m + 1))⟩

/-- Dressed energy eigenvalues $\varepsilon_0^- = -\Delta$ (`none`) and
$\varepsilon_{n+1}^\pm = (n + 1) \pm \sqrt{\Delta^2 + (n + 1)\lambda^2}$ (`some (n, ±)`). -/
def jcEigval (Δ lam : ℝ) : Option (ℕ × Bool) → ℝ
  | none => -Δ
  | some (n, true) => (n : ℝ) + 1 + Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  | some (n, false) => (n : ℝ) + 1 - Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)

@[simp] theorem jcEigval_none (Δ lam : ℝ) : jcEigval Δ lam none = -Δ := by rfl

@[simp] theorem jcEigval_some_true (Δ lam : ℝ) (n : ℕ) :
    jcEigval Δ lam (some (n, true)) =
      (n : ℝ) + 1 + Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) := by rfl

@[simp] theorem jcEigval_some_false (Δ lam : ℝ) (n : ℕ) :
    jcEigval Δ lam (some (n, false)) =
      (n : ℝ) + 1 - Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) := by rfl

/-- Unnormalized physical eigenstates $\Psi_0^-$ (`none`) and $\Psi_{n+1}^\pm$ (`some (n, ±)`)
of $H_{\mathrm{JC}}(\Delta, \lambda)$. -/
def jcEigenvec (Δ lam : ℝ) : Option (ℕ × Bool) → JCHilbert
  | none => ketGround 0
  | some (n, true) =>
    jcMk (((Δ + Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) : ℝ) : ℂ) • fockState n)
      (((Real.sqrt ((n : ℝ) + 1) * lam : ℝ) : ℂ) • fockState (n + 1))
  | some (n, false) =>
    jcMk (((Δ - Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) : ℝ) : ℂ) • fockState n)
      (((Real.sqrt ((n : ℝ) + 1) * lam : ℝ) : ℂ) • fockState (n + 1))

/-- Unfolding lemma for `jcEigenvec` at `none`. -/
theorem jcEigenvec_none (Δ lam : ℝ) : jcEigenvec Δ lam none = ketGround 0 := by rfl

/-- Unfolding lemma for `jcEigenvec` at `some (n, true)`. -/
theorem jcEigenvec_some_true (Δ lam : ℝ) (n : ℕ) :
    jcEigenvec Δ lam (some (n, true)) =
      jcMk (((Δ + Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) : ℝ) : ℂ) • fockState n)
        (((Real.sqrt ((n : ℝ) + 1) * lam : ℝ) : ℂ) • fockState (n + 1)) := by rfl

/-- Unfolding lemma for `jcEigenvec` at `some (n, false)`. -/
theorem jcEigenvec_some_false (Δ lam : ℝ) (n : ℕ) :
    jcEigenvec Δ lam (some (n, false)) =
      jcMk (((Δ - Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) : ℝ) : ℂ) • fockState n)
        (((Real.sqrt ((n : ℝ) + 1) * lam : ℝ) : ℂ) • fockState (n + 1)) := by rfl

/-- Every unnormalized Jaynes-Cummings eigenstate `jcEigenvec Δ lam i` lies in `jcDomain`. -/
theorem jcEigenvec_mem_jcDomain (Δ lam : ℝ) (i : Option (ℕ × Bool)) :
    jcEigenvec Δ lam i ∈ jcDomain := by
  rcases i with _ | ⟨n, b⟩
  · exact ⟨numOp.domain.zero_mem, fockState_mem_numOp_domain 0⟩
  · cases b <;>
      exact ⟨numOp.domain.smul_mem _ (fockState_mem_numOp_domain n),
        numOp.domain.smul_mem _ (fockState_mem_numOp_domain (n + 1))⟩

/-- The ground eigenstate `jcEigenvec Δ lam none` lies in $V_0$. -/
theorem jcEigenvec_mem_vnSubspace_zero (Δ lam : ℝ) :
    jcEigenvec Δ lam none ∈ vnSubspace 0 := by
  rw [mem_vnSubspace_zero_iff]
  exact ⟨1, by simp [jcEigenvec_none]⟩

/-- The unnormalized dressed eigenstate `jcEigenvec Δ lam (some (n, b))` lies in $V_{n+1}$. -/
theorem jcEigenvec_mem_vnSubspace_succ (Δ lam : ℝ) (n : ℕ) (b : Bool) :
    jcEigenvec Δ lam (some (n, b)) ∈ vnSubspace (n + 1) := by
  rw [mem_vnSubspace_succ_iff]
  cases b
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

private lemma jcHamiltonian_jcMk_basis (Δ lam : ℝ) (n : ℕ) (a b : ℂ) :
    jcHamiltonian Δ lam ⟨jcMk (a • fockState n) (b • fockState (n + 1)),
      ⟨numOp.domain.smul_mem _ (fockState_mem_numOp_domain n),
        numOp.domain.smul_mem _ (fockState_mem_numOp_domain (n + 1))⟩⟩ =
      jcMk
        (((((n : ℝ) + 1 + Δ : ℝ) : ℂ) * a +
            ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * b) • fockState n)
        ((((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * a +
            (((n : ℝ) + 1 - Δ : ℝ) : ℂ) * b) • fockState (n + 1)) := by
  have hu : a • fockState n ∈ numOp.domain :=
    numOp.domain.smul_mem _ (fockState_mem_numOp_domain n)
  have hv : b • fockState (n + 1) ∈ numOp.domain :=
    numOp.domain.smul_mem _ (fockState_mem_numOp_domain (n + 1))
  rw [jcHamiltonian_apply Δ lam hu hv]
  have hnu : numOp ⟨a • fockState n, hu⟩ = a • ((n : ℂ) • fockState n) := by
    have hsub : (⟨a • fockState n, hu⟩ : numOp.domain) =
        a • ⟨fockState n, fockState_mem_numOp_domain n⟩ := rfl
    rw [hsub, numOp.map_smul, numOp_fockState]
  have hnv : numOp ⟨b • fockState (n + 1), hv⟩ = b • (((n + 1 : ℕ) : ℂ) • fockState (n + 1)) := by
    have hsub : (⟨b • fockState (n + 1), hv⟩ : numOp.domain) =
        b • ⟨fockState (n + 1), fockState_mem_numOp_domain (n + 1)⟩ := rfl
    rw [hsub, numOp.map_smul, numOp_fockState]
  have hav : annihil ⟨b • fockState (n + 1), numOp_domain_le_annihil_domain hv⟩ =
      b • (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState n) := by
    have hsub : (⟨b • fockState (n + 1), numOp_domain_le_annihil_domain hv⟩ : annihil.domain) =
        b • ⟨fockState (n + 1), fockState_mem_annihil_domain (n + 1)⟩ := rfl
    rw [hsub, annihil.map_smul, annihil_fockState_succ]
  have hcu : create ⟨a • fockState n, numOp_domain_le_create_domain hu⟩ =
      a • (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockState (n + 1)) := by
    have hsub : (⟨a • fockState n, numOp_domain_le_create_domain hu⟩ : create.domain) =
        a • ⟨fockState n, fockState_mem_annihil_domain n⟩ := rfl
    rw [hsub, create.map_smul, create_fockState]
  rw [hnu, hnv, hav, hcu]
  apply jcHilbert_ext <;>
    · simp only [jcMk_fst, jcMk_snd, smul_smul, ← add_smul, ← sub_smul]
      congr 1; push_cast; ring

/-- Every unnormalized eigenstate `jcEigenvec Δ lam i` solves the eigenvalue equation
$H_{\mathrm{JC}}(\Delta, \lambda) \Psi = \varepsilon \Psi$. -/
theorem jcHamiltonian_jcEigenvec (Δ lam : ℝ) (i : Option (ℕ × Bool)) :
    jcHamiltonian Δ lam ⟨jcEigenvec Δ lam i, jcEigenvec_mem_jcDomain Δ lam i⟩ =
      (jcEigval Δ lam i : ℂ) • jcEigenvec Δ lam i := by
  rcases i with _ | ⟨n, b⟩
  · have hu0 : (0 : SymFock ℂ) ∈ numOp.domain := numOp.domain.zero_mem
    have hv0 : fockState 0 ∈ numOp.domain := fockState_mem_numOp_domain 0
    change jcHamiltonian Δ lam ⟨jcMk 0 (fockState 0), ⟨hu0, hv0⟩⟩ = _
    rw [jcHamiltonian_apply Δ lam hu0 hv0,
      show numOp ⟨0, hu0⟩ = 0 from numOp.map_zero,
      show create ⟨0, numOp_domain_le_create_domain hu0⟩ = 0 from create.map_zero,
      show annihil ⟨fockState 0, numOp_domain_le_annihil_domain hv0⟩ =
        0 from annihil_fockState_zero,
      numOp_fockState 0]
    simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, zero_sub,
      jcEigval_none, jcEigenvec, ketGround_def, Complex.ofReal_neg, ← neg_smul, jcMk_smul]
  · have hR2 : Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) ^ 2 =
        Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 := Real.sq_sqrt (by positivity)
    have hsqn : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    cases b
    · change jcHamiltonian Δ lam ⟨jcMk _ _, _⟩ = _
      rw [jcHamiltonian_jcMk_basis, jcEigenvec, jcMk_smul, jcEigval_some_false]
      apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
      · norm_cast; push_cast; linear_combination -hR2 + lam ^ 2 * hsqn
      · push_cast; ring
    · change jcHamiltonian Δ lam ⟨jcMk _ _, _⟩ = _
      rw [jcHamiltonian_jcMk_basis, jcEigenvec, jcMk_smul, jcEigval_some_true]
      apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
      · norm_cast; push_cast; linear_combination -hR2 + lam ^ 2 * hsqn
      · push_cast; ring

/-- Dressed-state mixing coefficient $c_n(\Delta, \lambda)$ for the upper eigenstate in $V_{n+1}$,
branching cleanly across $\Delta \ge 0$, $\Delta < 0$, and the degenerate case
$\Delta^2 + (n+1)\lambda^2 = 0$. -/
def dressedCos (Δ lam : ℝ) (n : ℕ) : ℝ :=
  let R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  if R = 0 then 1
  else if 0 ≤ Δ then (R + Δ) / Real.sqrt (2 * R * (R + Δ))
  else (lam * Real.sqrt ((n : ℝ) + 1)) / Real.sqrt (2 * R * (R - Δ))

/-- Dressed-state mixing coefficient $s_n(\Delta, \lambda)$ for the upper eigenstate in
$V_{n+1}$. -/
def dressedSin (Δ lam : ℝ) (n : ℕ) : ℝ :=
  let R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  if R = 0 then 0
  else if 0 ≤ Δ then (lam * Real.sqrt ((n : ℝ) + 1)) / Real.sqrt (2 * R * (R + Δ))
  else (R - Δ) / Real.sqrt (2 * R * (R - Δ))

/-- Unfolding lemma for `dressedCos`. -/
theorem dressedCos_def (Δ lam : ℝ) (n : ℕ) :
    dressedCos Δ lam n =
      let R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
      if R = 0 then 1
      else if 0 ≤ Δ then (R + Δ) / Real.sqrt (2 * R * (R + Δ))
      else (lam * Real.sqrt ((n : ℝ) + 1)) / Real.sqrt (2 * R * (R - Δ)) := by rfl

/-- Unfolding lemma for `dressedSin`. -/
theorem dressedSin_def (Δ lam : ℝ) (n : ℕ) :
    dressedSin Δ lam n =
      let R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
      if R = 0 then 0
      else if 0 ≤ Δ then (lam * Real.sqrt ((n : ℝ) + 1)) / Real.sqrt (2 * R * (R + Δ))
      else (R - Δ) / Real.sqrt (2 * R * (R - Δ)) := by rfl

private lemma abs_le_rabiSqrt (Δ lam : ℝ) (n : ℕ) :
    |Δ| ≤ Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- Exact normalization $c_n^2 + s_n^2 = 1$. -/
@[simp] theorem dressedCos_sq_add_dressedSin_sq (Δ lam : ℝ) (n : ℕ) :
    dressedCos Δ lam n ^ 2 + dressedSin Δ lam n ^ 2 = 1 := by
  dsimp only [dressedCos, dressedSin]
  set R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  have hR2 : R ^ 2 = Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hlam2 : (lam * Real.sqrt ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  by_cases hR0 : R = 0
  · simp [hR0]
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hAbs : |Δ| ≤ R := abs_le_rabiSqrt Δ lam n
    by_cases hΔ : 0 ≤ Δ
    · have hRpΔ : 0 < R + Δ := by linarith
      have hden : 0 < 2 * R * (R + Δ) := by positivity
      simp only [hR0, ↓reduceIte, hΔ]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hden.le, hlam2]
      have hnum : (R + Δ) ^ 2 + ((n : ℝ) + 1) * lam ^ 2 = 2 * R * (R + Δ) := by
        linear_combination -hR2
      rw [hnum, div_self hden.ne']
    · have hRmΔ : 0 < R - Δ := by linarith
      have hden : 0 < 2 * R * (R - Δ) := by positivity
      simp only [hR0, ↓reduceIte, hΔ]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hden.le, hlam2]
      have hnum : ((n : ℝ) + 1) * lam ^ 2 + (R - Δ) ^ 2 = 2 * R * (R - Δ) := by
        linear_combination -hR2
      rw [hnum, div_self hden.ne']

/-- Exact difference identity $c_n^2 - s_n^2 = \Delta / \sqrt{\Delta^2 + (n+1)\lambda^2}$
when $\Delta^2 + (n+1)\lambda^2 \ne 0$. -/
theorem dressedCos_sq_sub_dressedSin_sq {Δ lam : ℝ} {n : ℕ}
    (hR : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 ≠ 0) :
    dressedCos Δ lam n ^ 2 - dressedSin Δ lam n ^ 2 =
      Δ / Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) := by
  dsimp only [dressedCos, dressedSin]
  set R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hR))
  have hR0 : R ≠ 0 := hRpos.ne'
  have hR2 : R ^ 2 = Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hlam2 : (lam * Real.sqrt ((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hAbs : |Δ| ≤ R := abs_le_rabiSqrt Δ lam n
  by_cases hΔ : 0 ≤ Δ
  · have hRpΔ : 0 < R + Δ := by linarith
    have hden : 0 < 2 * R * (R + Δ) := by positivity
    simp only [hR0, ↓reduceIte, hΔ]
    rw [div_pow, div_pow, ← sub_div, Real.sq_sqrt hden.le, hlam2]
    have hnum : (R + Δ) ^ 2 - ((n : ℝ) + 1) * lam ^ 2 = 2 * Δ * (R + Δ) := by
      linear_combination hR2
    rw [hnum]
    field_simp [hR0, hRpΔ.ne']
  · have hRmΔ : 0 < R - Δ := by linarith
    have hden : 0 < 2 * R * (R - Δ) := by positivity
    simp only [hR0, ↓reduceIte, hΔ]
    rw [div_pow, div_pow, ← sub_div, Real.sq_sqrt hden.le, hlam2]
    have hnum : ((n : ℝ) + 1) * lam ^ 2 - (R - Δ) ^ 2 = 2 * Δ * (R - Δ) := by
      linear_combination -hR2
    rw [hnum]
    field_simp [hR0, hRmΔ.ne']

/-- Exact product identity $2 c_n s_n = \lambda \sqrt{n+1} / \sqrt{\Delta^2 + (n+1)\lambda^2}$
when $\Delta^2 + (n+1)\lambda^2 \ne 0$. -/
theorem two_mul_dressedCos_mul_dressedSin {Δ lam : ℝ} {n : ℕ}
    (hR : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 ≠ 0) :
    2 * dressedCos Δ lam n * dressedSin Δ lam n =
      lam * Real.sqrt ((n : ℝ) + 1) / Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) := by
  dsimp only [dressedCos, dressedSin]
  set R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hR))
  have hR0 : R ≠ 0 := hRpos.ne'
  have hAbs : |Δ| ≤ R := abs_le_rabiSqrt Δ lam n
  by_cases hΔ : 0 ≤ Δ
  · have hRpΔ : 0 < R + Δ := by linarith
    have hden : 0 < 2 * R * (R + Δ) := by positivity
    simp only [hR0, ↓reduceIte, hΔ]
    rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hden.le]
    field_simp [hR0, hRpΔ.ne']
  · have hRmΔ : 0 < R - Δ := by linarith
    have hden : 0 < 2 * R * (R - Δ) := by positivity
    simp only [hR0, ↓reduceIte, hΔ]
    rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hden.le]
    field_simp [hR0, hRmΔ.ne']

private lemma dressed_eig_eq_one (Δ lam : ℝ) (n : ℕ) :
    (Δ - Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)) * dressedCos Δ lam n +
      lam * Real.sqrt ((n : ℝ) + 1) * dressedSin Δ lam n = 0 := by
  dsimp only [dressedCos, dressedSin]
  set R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  have hR2 : R ^ 2 = Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hsqn : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  by_cases hR0 : R = 0
  · have h0 : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 = 0 := by
      have := congrArg (· ^ 2) hR0
      simpa [hR2] using this
    have hΔ0 : Δ = 0 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n + 1 by positivity) (sq_nonneg lam)]
    have hlam0 : lam = 0 := by nlinarith [sq_nonneg Δ]
    simp [hR0, hΔ0, hlam0]
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hAbs : |Δ| ≤ R := abs_le_rabiSqrt Δ lam n
    by_cases hΔ : 0 ≤ Δ
    · have hden : Real.sqrt (2 * R * (R + Δ)) ≠ 0 := by
        apply Real.sqrt_ne_zero'.mpr; nlinarith
      simp only [hR0, ↓reduceIte, hΔ]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]
      left
      linear_combination -hR2 + lam ^ 2 * hsqn
    · simp only [hR0, ↓reduceIte, hΔ]
      ring

private lemma dressed_eig_eq_two (Δ lam : ℝ) (n : ℕ) :
    lam * Real.sqrt ((n : ℝ) + 1) * dressedCos Δ lam n -
      (Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) + Δ) * dressedSin Δ lam n = 0 := by
  dsimp only [dressedCos, dressedSin]
  set R := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
  have hR2 : R ^ 2 = Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hsqn : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  by_cases hR0 : R = 0
  · have h0 : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 = 0 := by
      have := congrArg (· ^ 2) hR0
      simpa [hR2] using this
    have hlam0 : lam = 0 := by nlinarith [sq_nonneg Δ]
    simp [hR0, hlam0]
  · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
    have hAbs : |Δ| ≤ R := abs_le_rabiSqrt Δ lam n
    by_cases hΔ : 0 ≤ Δ
    · simp only [hR0, ↓reduceIte, hΔ]
      ring
    · simp only [hR0, ↓reduceIte, hΔ]
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_zero_iff]
      left
      linear_combination -hR2 + lam ^ 2 * hsqn

/-- Normalized dressed eigenvectors $\tilde\Psi_{n+1}^\pm$ and $\Psi_0^-$ indexed by
`Option (ℕ × Bool)`. -/
def dressedVec (Δ lam : ℝ) : Option (ℕ × Bool) → JCHilbert
  | none => ketGround 0
  | some (n, true) =>
    jcMk ((dressedCos Δ lam n : ℂ) • fockState n)
      ((dressedSin Δ lam n : ℂ) • fockState (n + 1))
  | some (n, false) =>
    jcMk ((dressedSin Δ lam n : ℂ) • fockState n)
      (-(dressedCos Δ lam n : ℂ) • fockState (n + 1))

/-- Unfolding lemma for `dressedVec` at `none`. -/
theorem dressedVec_none (Δ lam : ℝ) : dressedVec Δ lam none = ketGround 0 := by rfl

/-- Unfolding lemma for `dressedVec` at `some (n, true)`. -/
theorem dressedVec_some_true (Δ lam : ℝ) (n : ℕ) :
    dressedVec Δ lam (some (n, true)) =
      jcMk ((dressedCos Δ lam n : ℂ) • fockState n)
        ((dressedSin Δ lam n : ℂ) • fockState (n + 1)) := by rfl

/-- Unfolding lemma for `dressedVec` at `some (n, false)`. -/
theorem dressedVec_some_false (Δ lam : ℝ) (n : ℕ) :
    dressedVec Δ lam (some (n, false)) =
      jcMk ((dressedSin Δ lam n : ℂ) • fockState n)
        (-(dressedCos Δ lam n : ℂ) • fockState (n + 1)) := by rfl

/-- Every normalized dressed eigenstate `dressedVec Δ lam i` lies in `jcDomain`. -/
theorem dressedVec_mem_jcDomain (Δ lam : ℝ) (i : Option (ℕ × Bool)) :
    dressedVec Δ lam i ∈ jcDomain := by
  rcases i with _ | ⟨n, b⟩
  · exact ⟨numOp.domain.zero_mem, fockState_mem_numOp_domain 0⟩
  · cases b <;>
      exact ⟨numOp.domain.smul_mem _ (fockState_mem_numOp_domain n),
        numOp.domain.smul_mem _ (fockState_mem_numOp_domain (n + 1))⟩

/-- Every normalized dressed state `dressedVec Δ lam (some (n, b))` lies in $V_{n+1}$. -/
theorem dressedVec_mem_vnSubspace_succ (Δ lam : ℝ) (n : ℕ) (b : Bool) :
    dressedVec Δ lam (some (n, b)) ∈ vnSubspace (n + 1) := by
  rw [mem_vnSubspace_succ_iff]
  cases b
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Orthonormality of `dressedVec Δ lam`. -/
theorem orthonormal_dressedVec (Δ lam : ℝ) : Orthonormal ℂ (dressedVec Δ lam) := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with _ | ⟨m, b₁⟩ <;> rcases j with _ | ⟨n, b₂⟩
  · simp only [dressedVec, ketGround_def]
    rw [inner_jcMk, inner_zero_left, zero_add, inner_fockState]; simp
  · cases b₂ <;>
      · simp only [dressedVec, ketGround_def]
        rw [inner_jcMk, inner_zero_left, zero_add, inner_smul_right, inner_fockState]
        simp
  · cases b₁ <;>
      · simp only [dressedVec, ketGround_def]
        rw [inner_jcMk, inner_zero_right, zero_add, inner_smul_left, inner_fockState]
        simp
  · by_cases hmn : m = n
    · subst hmn
      cases b₁ <;> cases b₂
      · dsimp only [dressedVec]
        rw [inner_jcMk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_fockState, inner_fockState]
        simp
        norm_cast; linear_combination dressedCos_sq_add_dressedSin_sq Δ lam m
      · dsimp only [dressedVec]
        rw [inner_jcMk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_fockState, inner_fockState]
        simp
        ring
      · dsimp only [dressedVec]
        rw [inner_jcMk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_fockState, inner_fockState]
        simp
        ring
      · dsimp only [dressedVec]
        rw [inner_jcMk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_fockState, inner_fockState]
        simp
        norm_cast; linear_combination dressedCos_sq_add_dressedSin_sq Δ lam m
    · cases b₁ <;> cases b₂ <;>
        · dsimp only [dressedVec]
          rw [inner_jcMk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_fockState, inner_fockState]
          simp [hmn]

/-- Expansion of $|e\rangle \otimes |n\rangle$ in normalized dressed states. -/
theorem ketExcited_eq_dressedVec (Δ lam : ℝ) (n : ℕ) :
    ketExcited n =
      (dressedCos Δ lam n : ℂ) • dressedVec Δ lam (some (n, true)) +
        (dressedSin Δ lam n : ℂ) • dressedVec Δ lam (some (n, false)) := by
  simp only [dressedVec, jcMk_smul, jcMk_add, ketExcited_def]
  apply jcHilbert_ext
  · change fockState n = _
    simp only [jcMk_fst, smul_smul, ← add_smul]
    have h1 : (dressedCos Δ lam n : ℂ) * dressedCos Δ lam n +
        (dressedSin Δ lam n : ℂ) * dressedSin Δ lam n = 1 := by
      norm_cast; linear_combination dressedCos_sq_add_dressedSin_sq Δ lam n
    rw [h1, one_smul]
  · change (0 : SymFock ℂ) = _
    simp only [jcMk_snd, smul_smul, ← add_smul]
    rw [show (dressedCos Δ lam n : ℂ) * dressedSin Δ lam n +
        (dressedSin Δ lam n : ℂ) * -(dressedCos Δ lam n : ℂ) = 0 by ring, zero_smul]

/-- Expansion of $|g\rangle \otimes |n+1\rangle$ in normalized dressed states. -/
theorem ketGround_succ_eq_dressedVec (Δ lam : ℝ) (n : ℕ) :
    ketGround (n + 1) =
      (dressedSin Δ lam n : ℂ) • dressedVec Δ lam (some (n, true)) -
        (dressedCos Δ lam n : ℂ) • dressedVec Δ lam (some (n, false)) := by
  dsimp only [dressedVec]
  rw [ketGround_def, sub_eq_add_neg, ← neg_smul, jcMk_smul, jcMk_smul, jcMk_add]
  apply jcHilbert_ext
  · change (0 : SymFock ℂ) = _
    simp only [jcMk_fst, smul_smul, ← add_smul]
    rw [show (dressedSin Δ lam n : ℂ) * dressedCos Δ lam n +
        (-(dressedCos Δ lam n : ℂ)) * dressedSin Δ lam n = 0 by ring, zero_smul]
  · change fockState (n + 1) = _
    simp only [jcMk_snd, smul_smul, ← add_smul]
    have h1 : (dressedSin Δ lam n : ℂ) * dressedSin Δ lam n +
        (-(dressedCos Δ lam n : ℂ)) * -(dressedCos Δ lam n : ℂ) = 1 := by
      norm_cast; linear_combination dressedCos_sq_add_dressedSin_sq Δ lam n
    rw [h1, one_smul]

/-- Completeness of `{dressedVec Δ lam i}` in `JCHilbert`. -/
theorem top_le_topologicalClosure_span_dressedVec (Δ lam : ℝ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (dressedVec Δ lam))).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range (dressedVec Δ lam))
  let K := S.topologicalClosure
  have hketE : ∀ n : ℕ, ketExcited n ∈ K := fun n ↦ by
    rw [ketExcited_eq_dressedVec Δ lam n]
    exact K.add_mem
      (K.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)))
      (K.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)))
  have hketG : ∀ n : ℕ, ketGround n ∈ K := fun n ↦ by
    cases n with
    | zero => exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨none, rfl⟩)
    | succ m =>
      rw [ketGround_succ_eq_dressedVec Δ lam m]
      exact K.sub_mem
        (K.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)))
        (K.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)))
  let inlL : SymFock ℂ →L[ℂ] JCHilbert :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (SymFock ℂ) (SymFock ℂ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ (SymFock ℂ) (SymFock ℂ)
  let inrL : SymFock ℂ →L[ℂ] JCHilbert :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (SymFock ℂ) (SymFock ℂ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℂ (SymFock ℂ) (SymFock ℂ)
  intro ψ _
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hsu : HasSum (fun n ↦ ⟪fockState n, u⟫_ℂ • ketExcited n) (jcMk u 0) :=
    ((hasSum_fockBasis u).map inlL.toLinearMap inlL.continuous).congr_fun fun n ↦
      (inlL.map_smul _ _).symm
  have hsv : HasSum (fun n ↦ ⟪fockState n, v⟫_ℂ • ketGround n) (jcMk 0 v) :=
    ((hasSum_fockBasis v).map inrL.toLinearMap inrL.continuous).congr_fun fun n ↦
      (inrL.map_smul _ _).symm
  have h1 : jcMk u 0 ∈ K :=
    (Submodule.isClosed_topologicalClosure S).mem_of_tendsto hsu
      (Eventually.of_forall fun s ↦ K.sum_mem fun n _ ↦ K.smul_mem _ (hketE n))
  have h2 : jcMk 0 v ∈ K :=
    (Submodule.isClosed_topologicalClosure S).mem_of_tendsto hsv
      (Eventually.of_forall fun s ↦ K.sum_mem fun n _ ↦ K.smul_mem _ (hketG n))
  have hsum : WithLp.toLp 2 (u, v) = jcMk u 0 + jcMk 0 v := by
    rw [jcMk_add, add_zero, zero_add]; rfl
  rw [hsum]
  exact K.add_mem h1 h2

/-- Complete orthonormal Hilbert basis of dressed states for $H_{\mathrm{JC}}(\Delta, \lambda)$. -/
def dressedBasis (Δ lam : ℝ) : HilbertBasis (Option (ℕ × Bool)) ℂ JCHilbert :=
  HilbertBasis.mk (orthonormal_dressedVec Δ lam) (top_le_topologicalClosure_span_dressedVec Δ lam)

@[simp] theorem coe_dressedBasis (Δ lam : ℝ) (i : Option (ℕ × Bool)) :
    dressedBasis Δ lam i = dressedVec Δ lam i := by
  simp [dressedBasis]

/-- Every `dressedVec Δ lam i` is an eigenvector of `jcHamiltonian Δ lam` with eigenvalue
`jcEigval Δ lam i`. -/
theorem jcHamiltonian_dressedVec (Δ lam : ℝ) (i : Option (ℕ × Bool)) :
    jcHamiltonian Δ lam ⟨dressedVec Δ lam i, dressedVec_mem_jcDomain Δ lam i⟩ =
      (jcEigval Δ lam i : ℂ) • dressedVec Δ lam i := by
  rcases i with _ | ⟨n, b⟩
  · simpa [dressedVec, jcEigenvec, jcEigval] using jcHamiltonian_jcEigenvec Δ lam none
  · have he1 := dressed_eig_eq_one Δ lam n
    have he2 := dressed_eig_eq_two Δ lam n
    cases b
    · change jcHamiltonian Δ lam ⟨jcMk _ _, _⟩ = _
      rw [jcHamiltonian_jcMk_basis, dressedVec, jcMk_smul, jcEigval_some_false]
      apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
      · norm_cast; push_cast; linear_combination -he2
      · norm_cast; push_cast; linear_combination he1
    · change jcHamiltonian Δ lam ⟨jcMk _ _, _⟩ = _
      rw [jcHamiltonian_jcMk_basis, dressedVec, jcMk_smul, jcEigval_some_true]
      apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
      · norm_cast; push_cast; linear_combination he1
      · norm_cast; push_cast; linear_combination he2

/-- Every subspace `vnSubspace n` is invariant under $H_{\mathrm{JC}}(\Delta, \lambda)$. -/
theorem jcHamiltonian_mem_vnSubspace (Δ lam : ℝ) (n : ℕ) {ψ : JCHilbert}
    (hψ : ψ ∈ vnSubspace n) :
    jcHamiltonian Δ lam ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ ∈ vnSubspace n := by
  cases n with
  | zero =>
    obtain ⟨c, hc⟩ := (mem_vnSubspace_zero_iff ψ).mp hψ
    subst hc
    have hsub :
        (⟨c • ketGround 0, vnSubspace_le_jcDomain 0 hψ⟩ : (jcHamiltonian Δ lam).domain) =
          c • ⟨jcEigenvec Δ lam none, jcEigenvec_mem_jcDomain Δ lam none⟩ := rfl
    rw [hsub, (jcHamiltonian Δ lam).map_smul, jcHamiltonian_jcEigenvec, jcEigenvec_none,
      jcEigval_none, mem_vnSubspace_zero_iff]
    exact ⟨c * ((-Δ : ℝ) : ℂ), by rw [smul_smul]⟩
  | succ m =>
    obtain ⟨c₁, c₂, hc⟩ := (mem_vnSubspace_succ_iff m ψ).mp hψ
    subst hc
    change jcHamiltonian Δ lam
      ⟨jcMk (c₁ • fockState m) (c₂ • fockState (m + 1)),
        ⟨numOp.domain.smul_mem _ (fockState_mem_numOp_domain m),
          numOp.domain.smul_mem _ (fockState_mem_numOp_domain (m + 1))⟩⟩ ∈ vnSubspace (m + 1)
    rw [jcHamiltonian_jcMk_basis, mem_vnSubspace_succ_iff]
    exact ⟨_, _, rfl⟩

/-- Every unnormalized eigenstate `jcEigenvec Δ lam i` is a real scalar multiple of the
normalized dressed vector `dressedVec Δ lam i`. -/
theorem jcEigenvec_eq_smul_dressedVec (Δ lam : ℝ) (i : Option (ℕ × Bool)) :
    ∃ c : ℝ, jcEigenvec Δ lam i = (c : ℂ) • dressedVec Δ lam i := by
  rcases i with _ | ⟨n, b⟩
  · exact ⟨1, by simp [jcEigenvec_none, dressedVec_none]⟩
  · set R : ℝ := Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2)
    set g : ℝ := lam * Real.sqrt ((n : ℝ) + 1)
    have hR_eq : Real.sqrt (Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2) = R := rfl
    have hg_eq : Real.sqrt ((n : ℝ) + 1) * lam = g := mul_comm _ _
    have hR2 : R ^ 2 = Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 := Real.sq_sqrt (by positivity)
    have hg2 : g ^ 2 = ((n : ℝ) + 1) * lam ^ 2 := by
      dsimp [g]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    by_cases hR0 : R = 0
    · have h0 : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 = 0 := by
        have := congrArg (· ^ 2) hR0
        simpa [hR2] using this
      have hΔ0 : Δ = 0 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (sq_nonneg lam)]
      have hlam0 : lam = 0 := by nlinarith [sq_nonneg Δ]
      refine ⟨0, ?_⟩
      cases b <;> simp [jcEigenvec, dressedVec, hΔ0, hlam0]
    · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      by_cases hΔ : 0 ≤ Δ
      · have hRpΔ : 0 < R + Δ := by linarith
        set D : ℝ := Real.sqrt (2 * R * (R + Δ))
        have hDpos : 0 < D := Real.sqrt_pos.mpr (by positivity)
        have hcos : dressedCos Δ lam n = (R + Δ) / D := by
          dsimp only [dressedCos]; simp [R, D, hR0, hΔ]
        have hsin : dressedSin Δ lam n = g / D := by
          dsimp only [dressedSin]; simp [R, D, g, hR0, hΔ]
        cases b
        · refine ⟨-(g * D) / (R + Δ), ?_⟩
          rw [jcEigenvec_some_false, hR_eq, hg_eq, dressedVec_some_false, jcMk_smul, hcos, hsin]
          apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
          · norm_cast
            have hc1 : -(g * D) / (R + Δ) * (g / D) = -(g ^ 2) / (R + Δ) := by
              field_simp [hDpos.ne', hRpΔ.ne']
            rw [hc1, eq_div_iff hRpΔ.ne']
            linear_combination -hR2 + hg2
          · norm_cast; field_simp [hDpos.ne', hRpΔ.ne']
        · refine ⟨D, ?_⟩
          rw [jcEigenvec_some_true, hR_eq, hg_eq, dressedVec_some_true, jcMk_smul, hcos, hsin]
          apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
          · norm_cast; field_simp [hDpos.ne']; ring
          · norm_cast; field_simp [hDpos.ne']
      · have hRmΔ : 0 < R - Δ := by linarith
        set D : ℝ := Real.sqrt (2 * R * (R - Δ))
        have hDpos : 0 < D := Real.sqrt_pos.mpr (by positivity)
        have hcos : dressedCos Δ lam n = g / D := by
          dsimp only [dressedCos]; simp [R, D, g, hR0, hΔ]
        have hsin : dressedSin Δ lam n = (R - Δ) / D := by
          dsimp only [dressedSin]; simp [R, D, hR0, hΔ]
        cases b
        · refine ⟨-D, ?_⟩
          rw [jcEigenvec_some_false, hR_eq, hg_eq, dressedVec_some_false, jcMk_smul, hcos, hsin]
          apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
          · norm_cast; field_simp [hDpos.ne']; ring
          · norm_cast; field_simp [hDpos.ne']
        · refine ⟨g * D / (R - Δ), ?_⟩
          rw [jcEigenvec_some_true, hR_eq, hg_eq, dressedVec_some_true, jcMk_smul, hcos, hsin]
          apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd, smul_smul] <;> congr 1
          · norm_cast
            have hc1 : g * D / (R - Δ) * (g / D) = g ^ 2 / (R - Δ) := by
              field_simp [hDpos.ne', hRmΔ.ne']
            rw [hc1, eq_div_iff hRmΔ.ne']
            linear_combination hR2 - hg2
          · norm_cast; field_simp [hDpos.ne', hRmΔ.ne']

/-- When $\lambda \ne 0$, every unnormalized eigenstate `jcEigenvec Δ lam i` is a nonzero real
scalar multiple of `dressedVec Δ lam i`. -/
theorem jcEigenvec_eq_smul_dressedVec_of_lam_ne_zero {Δ lam : ℝ} (hlam : lam ≠ 0)
    (i : Option (ℕ × Bool)) :
    ∃ c : ℝ, c ≠ 0 ∧ jcEigenvec Δ lam i = (c : ℂ) • dressedVec Δ lam i := by
  obtain ⟨c, hc⟩ := jcEigenvec_eq_smul_dressedVec Δ lam i
  refine ⟨c, ?_, hc⟩
  intro hc0
  rw [hc0, Complex.ofReal_zero, zero_smul] at hc
  rcases i with _ | ⟨n, b⟩
  · have hnorm : ‖jcEigenvec Δ lam none‖ = 0 := by rw [hc, norm_zero]
    rw [jcEigenvec_none, norm_ketGround] at hnorm
    exact one_ne_zero hnorm
  · have hinner : ⟪ketGround (n + 1), jcEigenvec Δ lam (some (n, b))⟫_ℂ = 0 := by
      rw [hc, inner_zero_right]
    cases b
    · rw [jcEigenvec_some_false, ketGround_def, inner_jcMk, inner_zero_left, zero_add,
        inner_smul_right, inner_fockState] at hinner
      simp only [↓reduceIte, mul_one, Complex.ofReal_eq_zero] at hinner
      exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam hinner
    · rw [jcEigenvec_some_true, ketGround_def, inner_jcMk, inner_zero_left, zero_add,
        inner_smul_right, inner_fockState] at hinner
      simp only [↓reduceIte, mul_one, Complex.ofReal_eq_zero] at hinner
      exact mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam hinner

/-! ### 2. Self-Adjointness and Diagonalization via `MeasureTheory.lpDiagonalOp` -/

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
        inner_annihilOp_eq_inner_createOp (1 : ℂ)
          ⟨x, numOp_domain_le_annihil_domain hx⟩
          ⟨annihil ⟨y, numOp_domain_le_annihil_domain hy⟩, annihil_mem_annihil_domain hy⟩

/-- Symmetry (formal self-adjointness) of `jcHamiltonian Δ lam` on `jcDomain`. -/
theorem jcHamiltonian_isFormalAdjoint (Δ lam : ℝ) :
    (jcHamiltonian Δ lam).IsFormalAdjoint (jcHamiltonian Δ lam) := by
  intro ψ φ
  rcases ψ with ⟨ψ, hψ⟩; rcases φ with ⟨φ, hφ⟩
  obtain ⟨⟨u₁, v₁⟩⟩ := ψ; obtain ⟨⟨u₂, v₂⟩⟩ := φ
  have hu₁ : u₁ ∈ numOp.domain := hψ.1; have hv₁ : v₁ ∈ numOp.domain := hψ.2
  have hu₂ : u₂ ∈ numOp.domain := hφ.1; have hv₂ : v₂ ∈ numOp.domain := hφ.2
  change ⟪jcHamiltonian Δ lam ⟨jcMk u₁ v₁, ⟨hu₁, hv₁⟩⟩, jcMk u₂ v₂⟫_ℂ =
    ⟪jcMk u₁ v₁, jcHamiltonian Δ lam ⟨jcMk u₂ v₂, ⟨hu₂, hv₂⟩⟩⟫_ℂ
  rw [jcHamiltonian_apply Δ lam hu₁ hv₁, jcHamiltonian_apply Δ lam hu₂ hv₂,
    inner_jcMk, inner_jcMk]
  have h1 := numOp_isSymmetric hu₁ hu₂
  have h2 := numOp_isSymmetric hv₁ hv₂
  have h3 : ⟪annihil ⟨v₁, numOp_domain_le_annihil_domain hv₁⟩, u₂⟫_ℂ =
      ⟪v₁, create ⟨u₂, numOp_domain_le_create_domain hu₂⟩⟫_ℂ :=
    inner_annihil_eq_inner_create
      ⟨v₁, numOp_domain_le_annihil_domain hv₁⟩ ⟨u₂, numOp_domain_le_create_domain hu₂⟩
  have h4 : ⟪create ⟨u₁, numOp_domain_le_create_domain hu₁⟩, v₂⟫_ℂ =
      ⟪u₁, annihil ⟨v₂, numOp_domain_le_annihil_domain hv₂⟩⟫_ℂ :=
    createOp_isFormalAdjoint_annihilOp (1 : ℂ)
      ⟨u₁, numOp_domain_le_create_domain hu₁⟩ ⟨v₂, numOp_domain_le_annihil_domain hv₂⟩
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [h1, h2, h3, h4]
  ring

private lemma norm_inner_fockState_eq (w : SymFock ℂ) (n : ℕ) :
    ‖⟪fockState n, w⟫_ℂ‖ = ‖w n‖ := by
  obtain ⟨c, hc⟩ := symSector_eq_smul_symPow_one n (w n)
  rw [fockState_def, inner_sectorIncl_left, hc, inner_smul_right, inner_symPow,
    show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 by simp, one_pow, mul_one,
    norm_smul, norm_symPow, norm_one, one_pow, mul_one]

private lemma mem_numOp_domain_iff_inner (w : SymFock ℂ) :
    w ∈ numOp.domain ↔ Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖⟪fockState n, w⟫_ℂ‖ ^ 2 := by
  rw [numOp_domain, mem_numberOp_domain_iff]
  simp_rw [norm_inner_fockState_eq]

private lemma mem_numOp_domain_iff_succ_inner (w : SymFock ℂ) :
    w ∈ numOp.domain ↔ Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖⟪fockState n, w⟫_ℂ‖ ^ 2 := by
  rw [mem_numOp_domain_iff_inner]
  have hbase : Summable fun n : ℕ ↦ ‖⟪fockState n, w⟫_ℂ‖ ^ 2 :=
    (hasSum_norm_sq_fockBasis w).summable
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((h.mul_left 2).add (hbase.mul_left 2))
    have hle : ((n : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) ^ 2 + 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    nlinarith [sq_nonneg ‖⟪fockState n, w⟫_ℂ‖]
  · intro h
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h
    have hle : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [n.cast_nonneg (α := ℝ)]
    nlinarith [sq_nonneg ‖⟪fockState n, w⟫_ℂ‖]

private lemma summable_option_nat_bool_iff {f : Option (ℕ × Bool) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ Summable fun n : ℕ ↦ f (some (n, true)) + f (some (n, false)) := by
  constructor
  · intro h
    have h1 : Summable fun n : ℕ ↦ f (some (n, true)) :=
      h.comp_injective fun m n hmn ↦ by cases hmn; rfl
    have h2 : Summable fun n : ℕ ↦ f (some (n, false)) :=
      h.comp_injective fun m n hmn ↦ by cases hmn; rfl
    exact h1.add h2
  · intro h
    refine summable_of_sum_le (c := f none + ∑' n : ℕ, (f (some (n, true)) + f (some (n, false))))
      hf fun s ↦ ?_
    let S : Finset ℕ := s.biUnion fun
      | none => ∅
      | some (n, _) => {n}
    let st : Finset (Option (ℕ × Bool)) := S.image fun n ↦ some (n, true)
    let sf : Finset (Option (ℕ × Bool)) := S.image fun n ↦ some (n, false)
    have hsub : s ⊆ insert none (st ∪ sf) := by
      intro x hx
      rcases x with _ | ⟨n, b⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        have hn : n ∈ S := Finset.mem_biUnion.mpr ⟨some (n, b), hx, Finset.mem_singleton_self n⟩
        cases b
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)
    have hdisj_tf : Disjoint st sf := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨m, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨n, _, hmn⟩
      cases hmn
    have hnone : none ∉ st ∪ sf := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hm | hm <;>
        rcases Finset.mem_image.mp hm with ⟨_, _, h0⟩ <;> cases h0
    have hle1 : ∑ i ∈ s, f i ≤ ∑ i ∈ insert none (st ∪ sf), f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    have hsum_ins : ∑ i ∈ insert none (st ∪ sf), f i =
        f none + (∑ i ∈ st, f i + ∑ i ∈ sf, f i) := by
      rw [Finset.sum_insert hnone, Finset.sum_union hdisj_tf]
    have hsum_st : ∑ i ∈ st, f i = ∑ n ∈ S, f (some (n, true)) :=
      Finset.sum_image fun _ _ _ _ hmn ↦ by cases hmn; rfl
    have hsum_sf : ∑ i ∈ sf, f i = ∑ n ∈ S, f (some (n, false)) :=
      Finset.sum_image fun _ _ _ _ hmn ↦ by cases hmn; rfl
    have htail : ∑ n ∈ S, (f (some (n, true)) + f (some (n, false))) ≤
        ∑' n : ℕ, (f (some (n, true)) + f (some (n, false))) :=
      h.sum_le_tsum S fun _ _ ↦ add_nonneg (hf _) (hf _)
    calc ∑ i ∈ s, f i
        ≤ f none + (∑ i ∈ st, f i + ∑ i ∈ sf, f i) := hle1.trans_eq hsum_ins
      _ = f none + ∑ n ∈ S, (f (some (n, true)) + f (some (n, false))) := by
          rw [hsum_st, hsum_sf, Finset.sum_add_distrib]
      _ ≤ f none + ∑' n : ℕ, (f (some (n, true)) + f (some (n, false))) := by linarith

private lemma inner_dressed_norm_sq (Δ lam : ℝ) (n : ℕ) (u v : SymFock ℂ) :
    ‖⟪dressedVec Δ lam (some (n, true)), jcMk u v⟫_ℂ‖ ^ 2 +
        ‖⟪dressedVec Δ lam (some (n, false)), jcMk u v⟫_ℂ‖ ^ 2 =
      ‖⟪fockState n, u⟫_ℂ‖ ^ 2 + ‖⟪fockState (n + 1), v⟫_ℂ‖ ^ 2 := by
  have h1 : ⟪dressedVec Δ lam (some (n, true)), jcMk u v⟫_ℂ =
      (dressedCos Δ lam n : ℂ) * ⟪fockState n, u⟫_ℂ +
        (dressedSin Δ lam n : ℂ) * ⟪fockState (n + 1), v⟫_ℂ := by
    dsimp only [dressedVec]
    rw [inner_jcMk, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  have h2 : ⟪dressedVec Δ lam (some (n, false)), jcMk u v⟫_ℂ =
      (dressedSin Δ lam n : ℂ) * ⟪fockState n, u⟫_ℂ -
        (dressedCos Δ lam n : ℂ) * ⟪fockState (n + 1), v⟫_ℂ := by
    dsimp only [dressedVec]
    rw [inner_jcMk, inner_smul_left, inner_smul_left, map_neg, Complex.conj_ofReal,
      Complex.conj_ofReal, sub_eq_add_neg, neg_mul]
  set a : ℂ := ⟪fockState n, u⟫_ℂ
  set b : ℂ := ⟪fockState (n + 1), v⟫_ℂ
  rw [h1, h2]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) *
    dressedCos_sq_add_dressedSin_sq Δ lam n

private lemma jcDomain_eq_unitaryConj_domain (Δ lam : ℝ) :
    jcDomain =
      (LinearPMap.unitaryConj (dressedBasis Δ lam).repr.symm
        (MeasureTheory.lpDiagonalOp (fun i ↦ (jcEigval Δ lam i : ℂ)))).domain := by
  ext ψ
  rw [LinearPMap.mem_unitaryConj_domain_iff, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  have hrepr : ∀ i : Option (ℕ × Bool),
      ((dressedBasis Δ lam).repr.symm.symm ψ) i = ⟪dressedVec Δ lam i, ψ⟫_ℂ := fun i ↦ by
    change (dressedBasis Δ lam).repr ψ i = _
    rw [HilbertBasis.repr_apply_apply, coe_dressedBasis]
  simp_rw [hrepr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [summable_option_nat_bool_iff (fun _ ↦ by positivity)]
  obtain ⟨⟨u, v⟩⟩ := ψ
  change jcMk u v ∈ jcDomain ↔ _
  rw [mem_jcDomain_iff, jcMk_fst, jcMk_snd, mem_numOp_domain_iff_succ_inner u,
    mem_numOp_domain_iff_inner v, ← summable_nat_add_iff (f := fun n ↦ (n : ℝ) ^ 2 *
      ‖⟪fockState n, v⟫_ℂ‖ ^ 2) 1]
  simp_rw [Nat.cast_add, Nat.cast_one]
  have hsum_uv : (Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖⟪fockState n, u⟫_ℂ‖ ^ 2) ∧
      (Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * ‖⟪fockState (n + 1), v⟫_ℂ‖ ^ 2) ↔
      Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
        (‖⟪fockState n, u⟫_ℂ‖ ^ 2 + ‖⟪fockState (n + 1), v⟫_ℂ‖ ^ 2) := by
    constructor
    · rintro ⟨hu, hv⟩; exact (hu.add hv).congr fun n ↦ by ring
    · intro h
      refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h,
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h⟩ <;>
        nlinarith [sq_nonneg ((n : ℝ) + 1), sq_nonneg ‖⟪fockState n, u⟫_ℂ‖,
          sq_nonneg ‖⟪fockState (n + 1), v⟫_ℂ‖]
  rw [hsum_uv]
  set N₀ : ℕ := Nat.ceil (8 * lam ^ 2 + 4 * |Δ| + 1)
  conv_lhs => rw [← summable_nat_add_iff N₀]
  conv_rhs => rw [← summable_nat_add_iff N₀]
  have hbound : ∀ m : ℕ, let n := m + N₀
      (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ 2 *
        (‖⟪fockState n, u⟫_ℂ‖ ^ 2 + ‖⟪fockState (n + 1), v⟫_ℂ‖ ^ 2)) ≤
      jcEigval Δ lam (some (n, true)) ^ 2 * ‖⟪dressedVec Δ lam (some (n, true)), jcMk u v⟫_ℂ‖ ^ 2 +
        jcEigval Δ lam (some (n, false)) ^ 2 *
          ‖⟪dressedVec Δ lam (some (n, false)), jcMk u v⟫_ℂ‖ ^ 2 ∧
      jcEigval Δ lam (some (n, true)) ^ 2 * ‖⟪dressedVec Δ lam (some (n, true)), jcMk u v⟫_ℂ‖ ^ 2 +
        jcEigval Δ lam (some (n, false)) ^ 2 *
          ‖⟪dressedVec Δ lam (some (n, false)), jcMk u v⟫_ℂ‖ ^ 2 ≤
      (9 / 4 : ℝ) * (((n : ℝ) + 1) ^ 2 *
        (‖⟪fockState n, u⟫_ℂ‖ ^ 2 + ‖⟪fockState (n + 1), v⟫_ℂ‖ ^ 2)) := by
    intro m
    set n := m + N₀
    set N : ℝ := (n : ℝ) + 1
    set R : ℝ := Real.sqrt (Δ ^ 2 + N * lam ^ 2)
    have hNbig : 8 * lam ^ 2 + 4 * |Δ| + 1 ≤ N := by
      have hceil : 8 * lam ^ 2 + 4 * |Δ| + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
      have hm : (N₀ : ℝ) ≤ n := by exact_mod_cast Nat.le_add_left N₀ m
      linarith
    have hNpos : 0 < N := by positivity
    have hR2 : R ^ 2 = Δ ^ 2 + N * lam ^ 2 := Real.sq_sqrt (by positivity)
    have h4R : (2 * R) ^ 2 ≤ N ^ 2 := by
      have h1 : 16 * Δ ^ 2 ≤ N ^ 2 := by
        have : 4 * |Δ| ≤ N := by linarith [sq_nonneg lam]
        nlinarith [abs_nonneg Δ, sq_abs Δ]
      have h2 : 8 * lam ^ 2 * N ≤ N ^ 2 := by
        have : 8 * lam ^ 2 ≤ N := by linarith [abs_nonneg Δ]
        nlinarith
      nlinarith
    have h2RN : 2 * R ≤ N := by nlinarith [Real.sqrt_nonneg (Δ ^ 2 + N * lam ^ 2)]
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    have hlow_t : (1 / 4 : ℝ) * N ^ 2 ≤ (N + R) ^ 2 := by nlinarith
    have hlow_f : (1 / 4 : ℝ) * N ^ 2 ≤ (N - R) ^ 2 := by nlinarith
    have hhi_t : (N + R) ^ 2 ≤ (9 / 4 : ℝ) * N ^ 2 := by nlinarith
    have hhi_f : (N - R) ^ 2 ≤ (9 / 4 : ℝ) * N ^ 2 := by nlinarith
    have hpair := inner_dressed_norm_sq Δ lam n u v
    have hA : 0 ≤ ‖⟪dressedVec Δ lam (some (n, true)), jcMk u v⟫_ℂ‖ ^ 2 := sq_nonneg _
    have hB : 0 ≤ ‖⟪dressedVec Δ lam (some (n, false)), jcMk u v⟫_ℂ‖ ^ 2 := sq_nonneg _
    simp only [jcEigval_some_true, jcEigval_some_false]
    constructor
    · rw [← hpair]; nlinarith
    · rw [← hpair]; nlinarith
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ (hbound m).2)
      (h.mul_left (9 / 4))
  · intro h
    have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ (hbound m).1) h
    exact (hs.mul_left 4).congr fun m ↦ by ring

/-- Exact unitary equivalence between $H_{\mathrm{JC}}(\Delta, \lambda)$ and the diagonal
$\ell^2$-multiplication operator `MeasureTheory.lpDiagonalOp` in the dressed basis. -/
theorem jcHamiltonian_eq_unitaryConj_lpDiagonalOp (Δ lam : ℝ) :
    jcHamiltonian Δ lam =
      LinearPMap.unitaryConj (dressedBasis Δ lam).repr.symm
        (MeasureTheory.lpDiagonalOp fun i ↦ (jcEigval Δ lam i : ℂ)) := by
  let U := (dressedBasis Δ lam).repr.symm
  let D := MeasureTheory.lpDiagonalOp fun i ↦ (jcEigval Δ lam i : ℂ)
  refine LinearPMap.ext (jcDomain_eq_unitaryConj_domain Δ lam) fun ψ h₁ h₂ ↦ ?_
  apply (dressedBasis Δ lam).repr.injective
  refine lp.ext (funext fun i ↦ ?_)
  have hlhs : ((dressedBasis Δ lam).repr (jcHamiltonian Δ lam ⟨ψ, h₁⟩)) i =
      (jcEigval Δ lam i : ℂ) * ⟪dressedVec Δ lam i, ψ⟫_ℂ := by
    rw [HilbertBasis.repr_apply_apply, coe_dressedBasis,
      ← (jcHamiltonian_isFormalAdjoint Δ lam)
        ⟨dressedVec Δ lam i, dressedVec_mem_jcDomain Δ lam i⟩ ⟨ψ, h₁⟩,
      jcHamiltonian_dressedVec, inner_smul_left, Complex.conj_ofReal]
  have hrhs : ((dressedBasis Δ lam).repr (LinearPMap.unitaryConj U D ⟨ψ, h₂⟩)) i =
      (jcEigval Δ lam i : ℂ) * ⟪dressedVec Δ lam i, ψ⟫_ℂ := by
    change (U.symm (LinearPMap.unitaryConj U D ⟨ψ, h₂⟩)) i = _
    rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply, MeasureTheory.lpDiagonalOp_apply]
    change (jcEigval Δ lam i : ℂ) * ((dressedBasis Δ lam).repr ψ) i = _
    rw [HilbertBasis.repr_apply_apply, coe_dressedBasis]
  exact hlhs.trans hrhs.symm

/-- Self-adjointness of $H_{\mathrm{JC}}(\Delta, \lambda)$ on `jcDomain`. -/
theorem isSelfAdjoint_jcHamiltonian (Δ lam : ℝ) : IsSelfAdjoint (jcHamiltonian Δ lam) := by
  rw [jcHamiltonian_eq_unitaryConj_lpDiagonalOp]
  exact MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal _ _

/-! ### 3. $k$-SUSY Partner Spectrum, Self-Adjointness, Resonance, and Anti-JC -/

/-- Eigenvalues $\tilde\varepsilon_0^- = k - \sqrt{\delta^2 + k\lambda^2}$ and
$\tilde\varepsilon_{n+1}^\pm = n + 1 + k \pm \sqrt{\delta^2 + (n+1+k)\lambda^2}$ of
$H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$. -/
def partnerEigval (k : ℤ) (δ lam : ℝ) (i : Option (ℕ × Bool)) : ℝ :=
  jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i + k

@[simp] theorem partnerEigval_none (k : ℤ) (δ lam : ℝ) :
    partnerEigval k δ lam none = k - Real.sqrt (δ ^ 2 + k * lam ^ 2) := by
  simp [partnerEigval, sub_eq_neg_add]

/-- Explicit upper-branch partner eigenvalue $\tilde\varepsilon_{n+1}^+$ when
$0 \le \delta^2 + k\lambda^2$. -/
theorem partnerEigval_some_true {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) :
    partnerEigval k δ lam (some (n, true)) =
      ((n : ℝ) + 1 + k) + Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) := by
  have hrad : δ ^ 2 + (k : ℝ) * lam ^ 2 + ((n : ℝ) + 1) * lam ^ 2 =
      δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 := by ring
  simp only [partnerEigval, jcEigval_some_true, Real.sq_sqrt hcond, hrad]
  ring

/-- Explicit lower-branch partner eigenvalue $\tilde\varepsilon_{n+1}^-$ when
$0 \le \delta^2 + k\lambda^2$. -/
theorem partnerEigval_some_false {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) :
    partnerEigval k δ lam (some (n, false)) =
      ((n : ℝ) + 1 + k) - Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) := by
  have hrad : δ ^ 2 + (k : ℝ) * lam ^ 2 + ((n : ℝ) + 1) * lam ^ 2 =
      δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 := by ring
  simp only [partnerEigval, jcEigval_some_false, Real.sq_sqrt hcond, hrad]
  ring

/-- Unnormalized eigenstates $\tilde\Psi_0^-, \tilde\Psi_{n+1}^\pm$ of
$H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$. -/
def partnerEigenvec (k : ℤ) (δ lam : ℝ) : Option (ℕ × Bool) → JCHilbert :=
  jcEigenvec (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam

@[simp] theorem partnerEigenvec_none (k : ℤ) (δ lam : ℝ) :
    partnerEigenvec k δ lam none = ketGround 0 := by rfl

/-- Explicit upper-branch unnormalized partner eigenstate $\tilde\Psi_{n+1}^+$ when
$0 \le \delta^2 + k\lambda^2$. -/
theorem partnerEigenvec_some_true {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) :
    partnerEigenvec k δ lam (some (n, true)) =
      jcMk
        (((Real.sqrt (δ ^ 2 + k * lam ^ 2) +
            Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) : ℝ) : ℂ) • fockState n)
        (((Real.sqrt ((n : ℝ) + 1) * lam : ℝ) : ℂ) • fockState (n + 1)) := by
  have hrad : δ ^ 2 + (k : ℝ) * lam ^ 2 + ((n : ℝ) + 1) * lam ^ 2 =
      δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 := by ring
  simp only [partnerEigenvec, jcEigenvec, Real.sq_sqrt hcond, hrad]

/-- Explicit lower-branch unnormalized partner eigenstate $\tilde\Psi_{n+1}^-$ when
$0 \le \delta^2 + k\lambda^2$. -/
theorem partnerEigenvec_some_false {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) :
    partnerEigenvec k δ lam (some (n, false)) =
      jcMk
        (((Real.sqrt (δ ^ 2 + k * lam ^ 2) -
            Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) : ℝ) : ℂ) • fockState n)
        (((Real.sqrt ((n : ℝ) + 1) * lam : ℝ) : ℂ) • fockState (n + 1)) := by
  have hrad : δ ^ 2 + (k : ℝ) * lam ^ 2 + ((n : ℝ) + 1) * lam ^ 2 =
      δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 := by ring
  simp only [partnerEigenvec, jcEigenvec, Real.sq_sqrt hcond, hrad]

/-- Every unnormalized partner eigenstate `partnerEigenvec k δ lam i` lies in `jcDomain`. -/
theorem partnerEigenvec_mem_jcDomain (k : ℤ) (δ lam : ℝ) (i : Option (ℕ × Bool)) :
    partnerEigenvec k δ lam i ∈ jcDomain :=
  jcEigenvec_mem_jcDomain _ lam i

/-- Orthonormal dressed Hilbert basis for $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$. -/
def partnerBasis (k : ℤ) (δ lam : ℝ) : HilbertBasis (Option (ℕ × Bool)) ℂ JCHilbert :=
  dressedBasis (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam

@[simp] theorem coe_partnerBasis (k : ℤ) (δ lam : ℝ) (i : Option (ℕ × Bool)) :
    partnerBasis k δ lam i = dressedVec (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i := by
  simp [partnerBasis]

/-- Every dressed partner basis vector `partnerBasis k δ lam i` lies in `jcDomain`. -/
theorem partnerBasis_mem_jcDomain (k : ℤ) (δ lam : ℝ) (i : Option (ℕ × Bool)) :
    partnerBasis k δ lam i ∈ jcDomain := by
  rw [coe_partnerBasis]
  exact dressedVec_mem_jcDomain _ lam i

/-- Every subspace `vnSubspace n` is invariant under $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$. -/
theorem jcPartnerHamiltonian_mem_vnSubspace (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (n : ℕ) {ψ : JCHilbert} (hψ : ψ ∈ vnSubspace n) :
    jcPartnerHamiltonian k δ lam hcond ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ ∈ vnSubspace n := by
  have hadd : jcPartnerHamiltonian k δ lam hcond ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ =
      jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam ⟨ψ, vnSubspace_le_jcDomain n hψ⟩ +
        (k : ℂ) • ψ :=
    jcPartnerHamiltonian_eq_jcHamiltonian_add k δ lam hcond ⟨ψ, vnSubspace_le_jcDomain n hψ⟩
  rw [hadd]
  exact (vnSubspace n).add_mem
    (jcHamiltonian_mem_vnSubspace (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam n hψ)
    ((vnSubspace n).smul_mem (k : ℂ) hψ)

/-- When $\lambda \ne 0$, every unnormalized partner eigenstate `partnerEigenvec k δ lam i` is a
nonzero real scalar multiple of `partnerBasis k δ lam i`. -/
theorem partnerEigenvec_eq_smul_partnerBasis_of_lam_ne_zero {k : ℤ} {δ lam : ℝ} (hlam : lam ≠ 0)
    (i : Option (ℕ × Bool)) :
    ∃ c : ℝ, c ≠ 0 ∧ partnerEigenvec k δ lam i = (c : ℂ) • partnerBasis k δ lam i := by
  simpa [partnerEigenvec, coe_partnerBasis] using
    jcEigenvec_eq_smul_dressedVec_of_lam_ne_zero (Δ := Real.sqrt (δ ^ 2 + k * lam ^ 2)) hlam i

/-- Bounded-shift representation
$H_{\mathrm{JC}}^{(k)}(\delta,\lambda) =
  H_{\mathrm{JC}}(\sqrt{\delta^2+k\lambda^2},\lambda) + k I$
as a partial-map `vadd` perturbation. -/
theorem jcPartnerHamiltonian_eq_perturb_bounded (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    jcPartnerHamiltonian k δ lam hcond =
      ((k : ℂ) • ContinuousLinearMap.id ℂ JCHilbert).toLinearMap +ᵥ
        jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam := by
  refine LinearPMap.ext rfl fun ψ h₁ h₂ ↦ ?_
  rw [LinearPMap.vadd_apply]
  change jcPartnerHamiltonian k δ lam hcond ⟨ψ, h₁⟩ =
    ((k : ℂ) • ContinuousLinearMap.id ℂ JCHilbert) ψ +
      jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam ⟨ψ, h₂⟩
  refine (jcPartnerHamiltonian_eq_jcHamiltonian_add k δ lam hcond ⟨ψ, h₁⟩).trans ?_
  have heq : jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam ⟨ψ, h₁⟩ =
      jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam ⟨ψ, h₂⟩ := rfl
  rw [heq, smul_apply, ContinuousLinearMap.id_apply, add_comm]
  rfl

/-- Self-adjointness of the $k$-SUSY partner Hamiltonian $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$
for $0 \le \delta^2 + k\lambda^2$. -/
theorem isSelfAdjoint_jcPartnerHamiltonian (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    IsSelfAdjoint (jcPartnerHamiltonian k δ lam hcond) := by
  rw [jcPartnerHamiltonian_eq_perturb_bounded]
  have hk : IsSelfAdjoint ((k : ℂ) • ContinuousLinearMap.id ℂ JCHilbert) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [inner_smul_left, inner_smul_right]
  exact LinearPMap.isSelfAdjoint_perturb_bounded (isSelfAdjoint_jcHamiltonian _ lam) hk

/-- Eigenvalue equation
$H_{\mathrm{JC}}^{(k)}(\delta, \lambda) \tilde\Psi = \tilde\varepsilon \tilde\Psi$
for the unnormalized partner eigenstates `partnerEigenvec`. -/
theorem jcPartnerHamiltonian_partnerEigenvec (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (i : Option (ℕ × Bool)) :
    jcPartnerHamiltonian k δ lam hcond
      ⟨partnerEigenvec k δ lam i, partnerEigenvec_mem_jcDomain k δ lam i⟩ =
      (partnerEigval k δ lam i : ℂ) • partnerEigenvec k δ lam i := by
  have hadd := jcPartnerHamiltonian_eq_jcHamiltonian_add k δ lam hcond
    ⟨partnerEigenvec k δ lam i, partnerEigenvec_mem_jcDomain k δ lam i⟩
  refine hadd.trans ?_
  have heig := jcHamiltonian_jcEigenvec (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i
  change jcHamiltonian _ lam ⟨jcEigenvec _ lam i, jcEigenvec_mem_jcDomain _ lam i⟩ +
    (k : ℂ) • jcEigenvec _ lam i = _
  rw [heig, partnerEigval, partnerEigenvec]
  push_cast; rw [add_smul]

/-- Eigenvalue equation for `partnerBasis k δ lam i` under
$H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$. -/
theorem jcPartnerHamiltonian_dressedVec (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (i : Option (ℕ × Bool)) :
    jcPartnerHamiltonian k δ lam hcond
      ⟨partnerBasis k δ lam i, partnerBasis_mem_jcDomain k δ lam i⟩ =
      (partnerEigval k δ lam i : ℂ) • partnerBasis k δ lam i := by
  have hadd := jcPartnerHamiltonian_eq_jcHamiltonian_add k δ lam hcond
    ⟨partnerBasis k δ lam i, partnerBasis_mem_jcDomain k δ lam i⟩
  refine hadd.trans ?_
  have hd : jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
      ⟨partnerBasis k δ lam i, partnerBasis_mem_jcDomain k δ lam i⟩ =
      jcHamiltonian (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
        ⟨dressedVec (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i,
          dressedVec_mem_jcDomain (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i⟩ :=
    congrArg (jcHamiltonian _ lam) (Subtype.ext (coe_partnerBasis k δ lam i))
  change jcHamiltonian _ lam ⟨partnerBasis k δ lam i, partnerBasis_mem_jcDomain k δ lam i⟩ +
    (k : ℂ) • partnerBasis k δ lam i = _
  rw [hd, jcHamiltonian_dressedVec, ← coe_partnerBasis k δ lam i, partnerEigval]
  push_cast; rw [add_smul]

/-- Diagonalization of $H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$ via `MeasureTheory.lpDiagonalOp`. -/
theorem jcPartnerHamiltonian_eq_unitaryConj_lpDiagonalOp (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) :
    jcPartnerHamiltonian k δ lam hcond =
      LinearPMap.unitaryConj (partnerBasis k δ lam).repr.symm
        (MeasureTheory.lpDiagonalOp fun i ↦ (partnerEigval k δ lam i : ℂ)) := by
  let U := (partnerBasis k δ lam).repr.symm
  let D := MeasureTheory.lpDiagonalOp fun i ↦ (partnerEigval k δ lam i : ℂ)
  have hdom :
      (jcPartnerHamiltonian k δ lam hcond).domain = (LinearPMap.unitaryConj U D).domain := by
    have h0 := jcDomain_eq_unitaryConj_domain (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
    ext ψ
    rw [jcPartnerHamiltonian_domain, h0, LinearPMap.mem_unitaryConj_domain_iff,
      LinearPMap.mem_unitaryConj_domain_iff, MeasureTheory.lpDiagonalOp_domain,
      MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable,
      MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    let e := (partnerBasis k δ lam).repr ψ
    have heq : ∀ i : Option (ℕ × Bool),
        ((dressedBasis (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam).repr.symm.symm ψ) i = e i :=
      fun i ↦ by
        change (dressedBasis _ lam).repr ψ i = (partnerBasis k δ lam).repr ψ i
        rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, coe_dressedBasis,
          coe_partnerBasis]
    have heq2 : ∀ i : Option (ℕ × Bool), (U.symm ψ) i = e i := fun _ ↦ rfl
    simp_rw [heq, heq2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hbase : Summable fun i : Option (ℕ × Bool) ↦ ‖e i‖ ^ 2 := by
      simpa using (lp.memℓp e).summable (by norm_num)
    constructor
    · intro h
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
        ((h.mul_left 2).add (hbase.mul_left (2 * (k : ℝ) ^ 2)))
      rw [partnerEigval]
      have hsq : (jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i + k) ^ 2 ≤
          2 * jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i ^ 2 + 2 * (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i - k)]
      nlinarith [sq_nonneg ‖e i‖]
    · intro h
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
        ((h.mul_left 2).add (hbase.mul_left (2 * (k : ℝ) ^ 2)))
      simp_rw [partnerEigval] at h
      rw [partnerEigval]
      have hsq : jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i ^ 2 ≤
          2 * (jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i + k) ^ 2 + 2 * (k : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (jcEigval (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam i + 2 * k)]
      nlinarith [sq_nonneg ‖e i‖]
  refine LinearPMap.ext hdom fun ψ h₁ h₂ ↦ ?_
  apply (partnerBasis k δ lam).repr.injective
  refine lp.ext (funext fun i ↦ ?_)
  have hsym := (isSelfAdjoint_jcPartnerHamiltonian k δ lam hcond).isFormalAdjoint
  have hlhs : ((partnerBasis k δ lam).repr (jcPartnerHamiltonian k δ lam hcond ⟨ψ, h₁⟩)) i =
      (partnerEigval k δ lam i : ℂ) * ⟪partnerBasis k δ lam i, ψ⟫_ℂ := by
    have hadj := hsym ⟨partnerBasis k δ lam i, partnerBasis_mem_jcDomain k δ lam i⟩ ⟨ψ, h₁⟩
    rw [HilbertBasis.repr_apply_apply, ← hadj, jcPartnerHamiltonian_dressedVec,
      inner_smul_left, Complex.conj_ofReal]
  have hrhs : ((partnerBasis k δ lam).repr (LinearPMap.unitaryConj U D ⟨ψ, h₂⟩)) i =
      (partnerEigval k δ lam i : ℂ) * ⟪partnerBasis k δ lam i, ψ⟫_ℂ := by
    change (U.symm (LinearPMap.unitaryConj U D ⟨ψ, h₂⟩)) i = _
    rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply, MeasureTheory.lpDiagonalOp_apply]
    change (partnerEigval k δ lam i : ℂ) * ((partnerBasis k δ lam).repr ψ) i = _
    rw [HilbertBasis.repr_apply_apply]
  exact hlhs.trans hrhs.symm

/-- Spectral-shift formula $\tilde\varepsilon_{n+1}^\pm = \varepsilon_{n+2}^\pm$ for $k = 1$. -/
@[simp] theorem partnerEigval_one_some (δ lam : ℝ) (n : ℕ) (b : Bool) :
    partnerEigval 1 δ lam (some (n, b)) = jcEigval δ lam (some (n + 1, b)) := by
  cases b
  · rw [partnerEigval_some_false (by positivity), jcEigval_some_false]
    push_cast; ring
  · rw [partnerEigval_some_true (by positivity), jcEigval_some_true]
    push_cast; ring

/-- Spectral-shift formula $\tilde\varepsilon_0^- = \varepsilon_1^-$ for $k = 1$. -/
theorem partnerEigval_one_none (δ lam : ℝ) :
    partnerEigval 1 δ lam none = jcEigval δ lam (some (0, false)) := by
  simp [partnerEigval, jcEigval_some_false, sub_eq_neg_add]

/-- Spectral-shift formula $\tilde\varepsilon_{n+1}^\pm = \varepsilon_{n+k+1}^\pm$ for
nonnegative integer step $k \in \mathbb{N}$. -/
theorem partnerEigval_nat_some (k : ℕ) (δ lam : ℝ) (n : ℕ) (b : Bool) :
    partnerEigval (k : ℤ) δ lam (some (n, b)) = jcEigval δ lam (some (n + k, b)) := by
  have hrad : (n : ℝ) + 1 + ((k : ℤ) : ℝ) = ((n + k : ℕ) : ℝ) + 1 := by push_cast; ring
  cases b
  · rw [partnerEigval_some_false (by positivity), jcEigval_some_false, hrad]
  · rw [partnerEigval_some_true (by positivity), jcEigval_some_true, hrad]

/-- Spectral-shift formula $\tilde\varepsilon_0^- = \varepsilon_k^-$ for $k \in \mathbb{N}$ with
$k > 0$. -/
theorem partnerEigval_nat_none {k : ℕ} (hk : 0 < k) (δ lam : ℝ) :
    partnerEigval (k : ℤ) δ lam none = jcEigval δ lam (some (k - 1, false)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [partnerEigval_none, jcEigval_some_false]
  simp only [Nat.succ_sub_one]
  push_cast; ring

/-- For $\lambda \ne 0$, the lowest upper-branch level $\varepsilon_1^+$ is strictly below every
upper-branch eigenvalue $\tilde\varepsilon_{n+1}^+$ of $\tilde H_{\mathrm{JC}}^{(1)}$
(Eq. 2.13). -/
theorem jcEigval_one_pos_lt_partnerEigval_one_true {δ lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    jcEigval δ lam (some (0, true)) < partnerEigval 1 δ lam (some (n, true)) := by
  rw [partnerEigval_one_some, jcEigval_some_true, jcEigval_some_true]
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlt : δ ^ 2 + ((0 : ℝ) + 1) * lam ^ 2 < δ ^ 2 + ((n + 1 : ℕ) + 1) * lam ^ 2 := by
    push_cast
    nlinarith
  have hsqrt : Real.sqrt (δ ^ 2 + ((0 : ℝ) + 1) * lam ^ 2) <
      Real.sqrt (δ ^ 2 + ((n + 1 : ℕ) + 1) * lam ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hlt
  push_cast at hsqrt ⊢
  linarith

/-- Spectral-difference verification for Figure 2 ($\delta = 3$, $\lambda = 1$, $k = 2$): the two
lowest right-column levels $\varepsilon_0^- < \varepsilon_1^-$ lie strictly below the entire
spectrum of $\tilde H_{\mathrm{JC}}^{(2)}$, and the two lowest left-column levels
$\varepsilon_1^+ < \varepsilon_2^+$ lie strictly below its upper branch. -/
theorem fig2_params_spectral_gap :
    (jcEigval 3 1 none < jcEigval 3 1 (some (0, false)) ∧
      ∀ i : Option (ℕ × Bool), jcEigval 3 1 (some (0, false)) < partnerEigval 2 3 1 i) ∧
    (jcEigval 3 1 (some (0, true)) < jcEigval 3 1 (some (1, true)) ∧
      ∀ n : ℕ, jcEigval 3 1 (some (1, true)) < partnerEigval 2 3 1 (some (n, true))) := by
  have hsq10_low : (3 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq10_hi : Real.sqrt 10 < (7 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq11_low : (3 : ℝ) < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq11_hi : Real.sqrt 11 < (7 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have heps0m : jcEigval 3 1 none = -3 := by simp
  have heps1m : jcEigval 3 1 (some (0, false)) = 1 - Real.sqrt 10 := by
    rw [jcEigval_some_false]
    norm_num
  have heps1p : jcEigval 3 1 (some (0, true)) = 1 + Real.sqrt 10 := by
    rw [jcEigval_some_true]
    norm_num
  have heps2p : jcEigval 3 1 (some (1, true)) = 2 + Real.sqrt 11 := by
    rw [jcEigval_some_true]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [heps0m, heps1m]
    linarith
  · intro i
    rcases i with _ | ⟨n, b⟩
    · rw [heps1m, partnerEigval_none]
      norm_num
      linarith
    · cases b
      · rw [heps1m, partnerEigval_some_false (by norm_num)]
        push_cast
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hm : (10 : ℝ) < (3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2 := by linarith
        have hsqrt : Real.sqrt 10 < Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) hm
        have hsqA : Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) ^ 2 =
            (12 : ℝ) + (n : ℝ) := by
          rw [Real.sq_sqrt (by positivity)]
          ring
        have hsqB : Real.sqrt 10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
        have hsum_pos :
            (6 : ℝ) < Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) +
              Real.sqrt 10 := by
          linarith
        have hdiff_mul :
            (Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) - Real.sqrt 10) *
              (Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) +
                Real.sqrt 10) =
              (n : ℝ) + 2 := by
          linear_combination hsqA - hsqB
        have hinc :
            Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) - Real.sqrt 10 <
              (n : ℝ) + 2 := by
          nlinarith
        linarith
      · rw [heps1m, partnerEigval_some_true (by norm_num)]
        push_cast
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsqrt_nonneg :
            0 ≤ Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) :=
          Real.sqrt_nonneg _
        linarith
  · rw [heps1p, heps2p]
    linarith
  · intro n
    rw [heps2p, partnerEigval_some_true (by norm_num)]
    push_cast
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hm : (11 : ℝ) < (3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2 := by linarith
    have hsqrt : Real.sqrt 11 < Real.sqrt ((3 : ℝ) ^ 2 + ((n : ℝ) + 1 + 2) * (1 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) hm
    linarith

/-- Operator relation
$\tilde H_{\mathrm{JC}}^{(1)}(\delta) = H_{\mathrm{JC}}(\sqrt{\delta^2 + \lambda^2}) + 1$. -/
theorem jcPartnerOne_eq (δ lam : ℝ) :
    jcPartnerHamiltonian 1 δ lam (by positivity) =
      ((1 : ℂ) • ContinuousLinearMap.id ℂ JCHilbert).toLinearMap +ᵥ
        jcHamiltonian (Real.sqrt (δ ^ 2 + lam ^ 2)) lam := by
  simpa using jcPartnerHamiltonian_eq_perturb_bounded 1 δ lam (by positivity)

/-- Inductive step relation
$\tilde H_{\mathrm{JC}}^{(k+1)}(\delta) =
  \tilde H_{\mathrm{JC}}^{(1)}(\sqrt{\delta^2 + k\lambda^2}) + k$
for admissible $k$ and $k + 1$. -/
theorem jcPartnerHamiltonian_succ_eq (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (hcond1 : 0 ≤ δ ^ 2 + (k + 1 : ℤ) * lam ^ 2) :
    jcPartnerHamiltonian (k + 1) δ lam hcond1 =
      ((k : ℂ) • ContinuousLinearMap.id ℂ JCHilbert).toLinearMap +ᵥ
        jcPartnerHamiltonian 1 (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam (by positivity) := by
  refine LinearPMap.ext rfl fun ψ h₁ h₂ ↦ ?_
  rw [LinearPMap.vadd_apply]
  change jcPartnerHamiltonian (k + 1) δ lam hcond1 ⟨ψ, h₁⟩ =
    ((k : ℂ) • ContinuousLinearMap.id ℂ JCHilbert) ψ +
      jcPartnerHamiltonian 1 (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam (by positivity) ⟨ψ, h₂⟩
  have h1' : jcPartnerHamiltonian (k + 1) δ lam hcond1 ⟨ψ, h₁⟩ =
      jcHamiltonian (Real.sqrt (δ ^ 2 + (k + 1 : ℤ) * lam ^ 2)) lam ⟨ψ, h₁⟩ +
        ((k + 1 : ℤ) : ℂ) • ψ :=
    jcPartnerHamiltonian_eq_jcHamiltonian_add (k + 1) δ lam hcond1 ⟨ψ, h₁⟩
  have h2' : jcPartnerHamiltonian 1 (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam (by positivity)
        ⟨ψ, h₂⟩ =
      jcHamiltonian
        (Real.sqrt (Real.sqrt (δ ^ 2 + k * lam ^ 2) ^ 2 + ((1 : ℤ) : ℝ) * lam ^ 2))
        lam ⟨ψ, h₂⟩ + ((1 : ℤ) : ℂ) • ψ :=
    jcPartnerHamiltonian_eq_jcHamiltonian_add 1 (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
      (by positivity) ⟨ψ, h₂⟩
  rw [h1', h2']
  have hrad : Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) ^ 2 + ((1 : ℤ) : ℝ) * lam ^ 2 =
      δ ^ 2 + ((k + 1 : ℤ) : ℝ) * lam ^ 2 := by
    rw [Real.sq_sqrt hcond]; push_cast; ring
  have hsub :
      (⟨ψ, h₁⟩ :
        (jcHamiltonian (Real.sqrt (δ ^ 2 + (k + 1 : ℤ) * lam ^ 2)) lam).domain) =
        ⟨ψ, h₂⟩ := rfl
  rw [hrad, hsub, smul_apply, ContinuousLinearMap.id_apply]
  push_cast; module

/-- When $\delta^2 = n_0 \lambda^2$ ($n_0 \in \mathbb{N}$), the minimal allowed negative SUSY step
is $k = -n_0$, where $\delta^2 + k\lambda^2 = 0$ and (for $\lambda \ne 0$) no smaller integer
satisfies $\delta^2 + k\lambda^2 \ge 0$. -/
theorem hierarchyResonance_minimal {δ lam : ℝ} {n₀ : ℕ} (hδ : δ ^ 2 = (n₀ : ℝ) * lam ^ 2) :
    0 ≤ δ ^ 2 + ((-(n₀ : ℤ) : ℤ) : ℝ) * lam ^ 2 ∧
      δ ^ 2 + ((-(n₀ : ℤ) : ℤ) : ℝ) * lam ^ 2 = 0 ∧
      (lam ≠ 0 → ∀ k : ℤ, 0 ≤ δ ^ 2 + (k : ℝ) * lam ^ 2 ↔ -(n₀ : ℤ) ≤ k) := by
  have hzero : δ ^ 2 + ((-(n₀ : ℤ) : ℤ) : ℝ) * lam ^ 2 = 0 := by
    rw [hδ]; push_cast; ring
  refine ⟨hzero.ge, hzero, fun hlam k ↦ ?_⟩
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  rw [hδ]
  constructor
  · intro hk
    have hk' : 0 ≤ ((n₀ : ℝ) + (k : ℝ)) * lam ^ 2 := by linear_combination hk
    have hsum : (0 : ℝ) ≤ (n₀ : ℝ) + (k : ℝ) := nonneg_of_mul_nonneg_left hk' hlam2
    have hle : ((-(n₀ : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast hle
  · intro hk
    have hk' : ((-(n₀ : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsum : (0 : ℝ) ≤ (n₀ : ℝ) + (k : ℝ) := by push_cast at hk'; linarith
    nlinarith

/-- At $\delta^2 = n_0 \lambda^2$, the $k = -n_0$ partner Hamiltonian reduces to the resonant
Jaynes-Cummings Hamiltonian shifted by $-n_0$. -/
theorem jcPartnerHamiltonian_resonance {δ lam : ℝ} {n₀ : ℕ} (hδ : δ ^ 2 = (n₀ : ℝ) * lam ^ 2)
    (hcond : 0 ≤ δ ^ 2 + ((-(n₀ : ℤ) : ℤ) : ℝ) * lam ^ 2) :
    jcPartnerHamiltonian (-(n₀ : ℤ)) δ lam hcond =
      (((-(n₀ : ℤ) : ℤ) : ℂ) • ContinuousLinearMap.id ℂ JCHilbert).toLinearMap +ᵥ
        jcHamiltonian 0 lam := by
  have hzero : δ ^ 2 + ((-(n₀ : ℤ) : ℤ) : ℝ) * lam ^ 2 = 0 :=
    (hierarchyResonance_minimal hδ).2.1
  rw [jcPartnerHamiltonian_eq_perturb_bounded, hzero, Real.sqrt_zero]

end Papers.arxiv_2512_12647

end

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
# First-Order SUSY Intertwining Operator for the Jaynes-Cummings Hamiltonian

Formalization of the first-order supersymmetric intertwining construction from Section 2.2
(Eqs. 2.11--2.14) of `arXiv:2512.12647v3`
(`26_JCarxiv_revised2.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_12647.intertwiningK`: intertwining coupling parameter
  $K = (\delta - \sqrt{\delta^2 + \lambda^2}) / \lambda$.
* `Papers.arxiv_2512_12647.intertwiningOp`: the first-order SUSY intertwining operator
  $L(\delta, \lambda)$ on `(diagFieldOp annihil).domain`.
* `Papers.arxiv_2512_12647.jcFiniteDomain`: dense finite-particle core
  $\mathcal{F}_{\mathrm{fin}} \oplus \mathcal{F}_{\mathrm{fin}}$ invariant under
  `jcHamiltonian`, `jcPartnerHamiltonian`, and `intertwiningOp`.
* `Papers.arxiv_2512_12647.intertwining_apply_of_mem`,
  `Papers.arxiv_2512_12647.intertwining_apply_jcFiniteDomain`: the exact intertwining law
  $L H_{\mathrm{JC}}(\delta, \lambda) = \tilde H_{\mathrm{JC}}^{(1)}(\delta, \lambda) L$.
* `Papers.arxiv_2512_12647.intertwining_partner_succ_jcFiniteDomain`: iterative $k \to k+1$
  SUSY partner intertwining law $L_k H_{\mathrm{JC}}^{(k)} = H_{\mathrm{JC}}^{(k+1)} L_k$
  (Eq. 2.14).
* `Papers.arxiv_2512_12647.intertwiningOp_ketGround_zero`,
  `Papers.arxiv_2512_12647.intertwiningOp_partnerEigenvec_one_true`: annihilation of the
  ground state $|g\rangle \otimes |0\rangle$ and first excited partner eigenstate.

## Source correspondence

Corresponds to `26_JCarxiv_revised2.tex`, Section 2.2,
Eqs. (2.11)--(2.14).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_12647

open Complex Filter Set Submodule SymmetricFock PaperLib.SymmetricFock
open scoped InnerProductSpace LinearPMap Topology

/-! ### 1. Intertwining Coupling $K$ and Operator $L(\delta, \lambda)$ -/

/-- Intertwining coupling parameter $K = (\delta - \sqrt{\delta^2 + \lambda^2}) / \lambda$. -/
def intertwiningK (δ lam : ℝ) : ℝ := (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) / lam

/-- Unfolding lemma for `intertwiningK`. -/
theorem intertwiningK_def (δ lam : ℝ) :
    intertwiningK δ lam = (δ - Real.sqrt (δ ^ 2 + lam ^ 2)) / lam := by rfl

/-- Fundamental linear relation $\sqrt{\delta^2 + \lambda^2} + \lambda K = \delta$ for
$\lambda \ne 0$. -/
theorem realSqrt_add_lam_mul_intertwiningK {δ lam : ℝ} (hlam : lam ≠ 0) :
    Real.sqrt (δ ^ 2 + lam ^ 2) + lam * intertwiningK δ lam = δ := by
  rw [intertwiningK_def]
  field_simp [hlam]
  ring

/-- Conjugate product relation $K(\delta + \sqrt{\delta^2 + \lambda^2}) = -\lambda$ for
$\lambda \ne 0$. -/
theorem intertwiningK_mul_add {δ lam : ℝ} (hlam : lam ≠ 0) :
    intertwiningK δ lam * (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) = -lam := by
  rw [intertwiningK_def]
  have hR2 : Real.sqrt (δ ^ 2 + lam ^ 2) ^ 2 = δ ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_mul_eq_mul_div, div_eq_iff hlam]
  linear_combination -hR2

/-- Algebraic identity for $K^2 + 1$ when $\lambda \ne 0$. -/
theorem intertwiningK_sq_add_one {δ lam : ℝ} (hlam : lam ≠ 0) :
    intertwiningK δ lam ^ 2 + 1 =
      2 * Real.sqrt (δ ^ 2 + lam ^ 2) * (Real.sqrt (δ ^ 2 + lam ^ 2) - δ) / lam ^ 2 := by
  rw [intertwiningK_def]
  have hR2 : Real.sqrt (δ ^ 2 + lam ^ 2) ^ 2 = δ ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_pow, div_add_one (pow_ne_zero 2 hlam),
    div_eq_div_iff (pow_ne_zero 2 hlam) (pow_ne_zero 2 hlam)]
  linear_combination -lam ^ 2 * hR2

/-- First-order SUSY intertwining operator
$L(\delta, \lambda) = \begin{pmatrix} a^- & 0 \\ K & a^- \end{pmatrix}$
on `(diagFieldOp annihil).domain`. -/
@[expose] def intertwiningOp (δ lam : ℝ) : JCHilbert →ₗ.[ℂ] JCHilbert where
  domain := (diagFieldOp annihil).domain
  toFun :=
    { toFun := fun ψ ↦
        let u : SymFock ℂ := (WithLp.ofLp (ψ : JCHilbert)).1
        let v : SymFock ℂ := (WithLp.ofLp (ψ : JCHilbert)).2
        jcMk (annihil ⟨u, ψ.2.1⟩) ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, ψ.2.2⟩)
      map_add' := fun ψ φ ↦ by
        apply jcHilbert_ext
        · change annihil (⟨(WithLp.ofLp (ψ : JCHilbert)).1, ψ.2.1⟩ +
              ⟨(WithLp.ofLp (φ : JCHilbert)).1, φ.2.1⟩) =
            annihil ⟨_, ψ.2.1⟩ + annihil ⟨_, φ.2.1⟩
          exact annihil.map_add _ _
        · change (intertwiningK δ lam : ℂ) •
              ((WithLp.ofLp (ψ : JCHilbert)).1 + (WithLp.ofLp (φ : JCHilbert)).1) +
            annihil (⟨(WithLp.ofLp (ψ : JCHilbert)).2, ψ.2.2⟩ +
              ⟨(WithLp.ofLp (φ : JCHilbert)).2, φ.2.2⟩) =
            ((intertwiningK δ lam : ℂ) • (WithLp.ofLp (ψ : JCHilbert)).1 +
              annihil ⟨_, ψ.2.2⟩) +
            ((intertwiningK δ lam : ℂ) • (WithLp.ofLp (φ : JCHilbert)).1 +
              annihil ⟨_, φ.2.2⟩)
          rw [smul_add, annihil.map_add]
          abel
      map_smul' := fun c ψ ↦ by
        apply jcHilbert_ext
        · change annihil (c • ⟨(WithLp.ofLp (ψ : JCHilbert)).1, ψ.2.1⟩) =
            c • annihil ⟨_, ψ.2.1⟩
          exact annihil.map_smul _ _
        · change (intertwiningK δ lam : ℂ) • (c • (WithLp.ofLp (ψ : JCHilbert)).1) +
              annihil (c • ⟨(WithLp.ofLp (ψ : JCHilbert)).2, ψ.2.2⟩) =
            c • ((intertwiningK δ lam : ℂ) • (WithLp.ofLp (ψ : JCHilbert)).1 +
              annihil ⟨_, ψ.2.2⟩)
          rw [annihil.map_smul, smul_add, smul_smul, smul_smul, mul_comm c] }

@[simp] theorem intertwiningOp_domain (δ lam : ℝ) :
    (intertwiningOp δ lam).domain = (diagFieldOp annihil).domain := by rfl

/-- Explicit action of `intertwiningOp δ lam` on `jcMk u v`. -/
theorem intertwiningOp_apply (δ lam : ℝ) {u v : SymFock ℂ}
    (hu : u ∈ annihil.domain) (hv : v ∈ annihil.domain) :
    intertwiningOp δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩ =
      jcMk (annihil ⟨u, hu⟩) ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv⟩) := by rfl

/-! ### 2. Dense Invariant Finite-Particle Core `jcFiniteDomain` -/

/-- Dense finite-particle core $\mathcal{F}_{\mathrm{fin}} \oplus \mathcal{F}_{\mathrm{fin}}$
of `JCHilbert`. -/
def jcFiniteDomain : Submodule ℂ JCHilbert where
  carrier := {ψ : JCHilbert |
    (WithLp.ofLp ψ).1 ∈ FiniteParticleSubmodule ℂ ∧
      (WithLp.ofLp ψ).2 ∈ FiniteParticleSubmodule ℂ}
  zero_mem' := ⟨(FiniteParticleSubmodule ℂ).zero_mem, (FiniteParticleSubmodule ℂ).zero_mem⟩
  add_mem' h₁ h₂ := ⟨(FiniteParticleSubmodule ℂ).add_mem h₁.1 h₂.1,
    (FiniteParticleSubmodule ℂ).add_mem h₁.2 h₂.2⟩
  smul_mem' c _ h := ⟨(FiniteParticleSubmodule ℂ).smul_mem c h.1,
    (FiniteParticleSubmodule ℂ).smul_mem c h.2⟩

@[simp] theorem mem_jcFiniteDomain_iff (ψ : JCHilbert) :
    ψ ∈ jcFiniteDomain ↔
      (WithLp.ofLp ψ).1 ∈ FiniteParticleSubmodule ℂ ∧
        (WithLp.ofLp ψ).2 ∈ FiniteParticleSubmodule ℂ :=
  Iff.rfl

private lemma finiteParticleSubmodule_le_numOp_domain :
    FiniteParticleSubmodule ℂ ≤ numOp.domain := by
  intro u hu
  rw [numOp_domain, mem_numberOp_domain_iff]
  rw [mem_finiteParticleSubmodule_iff] at hu
  refine summable_of_ne_finset_zero (s := hu.toFinset) fun n hn ↦ ?_
  have h0 : u n = 0 := by
    by_contra hne
    exact hn (hu.mem_toFinset.mpr hne)
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]

/-- `jcFiniteDomain` is contained in `jcDomain`. -/
theorem jcFiniteDomain_le_jcDomain : jcFiniteDomain ≤ jcDomain := fun _ h ↦
  ⟨finiteParticleSubmodule_le_numOp_domain h.1, finiteParticleSubmodule_le_numOp_domain h.2⟩

/-- `jcFiniteDomain` is contained in `(diagFieldOp annihil).domain`. -/
theorem jcFiniteDomain_le_annihil_domain : jcFiniteDomain ≤ (diagFieldOp annihil).domain :=
  jcFiniteDomain_le_jcDomain.trans jcDomain_le_annihil_domain

/-- `jcFiniteDomain` is norm-dense in `JCHilbert`. -/
theorem dense_jcFiniteDomain : Dense (jcFiniteDomain : Set JCHilbert) := by
  intro ψ
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu : u ∈ closure (FiniteParticleSubmodule ℂ : Set (SymFock ℂ)) :=
    dense_finiteParticleSubmodule u
  have hv : v ∈ closure (FiniteParticleSubmodule ℂ : Set (SymFock ℂ)) :=
    dense_finiteParticleSubmodule v
  obtain ⟨u', hu', hdu⟩ := Metric.mem_closure_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨v', hv', hdv⟩ := Metric.mem_closure_iff.mp hv (ε / 2) (half_pos hε)
  refine ⟨jcMk u' v', ⟨hu', hv'⟩, ?_⟩
  have hdist : dist (WithLp.toLp 2 (u, v) : JCHilbert) (jcMk u' v') ^ 2 =
      dist u u' ^ 2 + dist v v' ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : (WithLp.toLp 2 (u, v) : JCHilbert) - jcMk u' v' = jcMk (u - u') (v - v') := rfl
    rw [hsub, norm_sq_jcMk]
  have hsq : dist (WithLp.toLp 2 (u, v) : JCHilbert) (jcMk u' v') ^ 2 < ε ^ 2 := by
    rw [hdist]
    have h1 : dist u u' ^ 2 < (ε / 2) ^ 2 := by nlinarith [dist_nonneg (x := u) (y := u')]
    have h2 : dist v v' ^ 2 < (ε / 2) ^ 2 := by nlinarith [dist_nonneg (x := v) (y := v')]
    linarith [sq_nonneg ε]
  nlinarith [dist_nonneg (x := (WithLp.toLp 2 (u, v) : JCHilbert)) (y := jcMk u' v')]

private lemma numOp_mem_finiteParticleSubmodule {u : SymFock ℂ}
    (hu_fin : u ∈ FiniteParticleSubmodule ℂ) (hu : u ∈ numOp.domain) :
    numOp ⟨u, hu⟩ ∈ FiniteParticleSubmodule ℂ := by
  rw [mem_finiteParticleSubmodule_iff] at hu_fin ⊢
  refine hu_fin.subset fun n hn h0 ↦ hn ?_
  change (numberOp (H := ℂ) ⟨u, hu⟩) n = 0
  rw [numberOp_apply, h0, smul_zero]

private lemma annihil_mem_finiteParticleSubmodule {u : SymFock ℂ}
    (hu_fin : u ∈ FiniteParticleSubmodule ℂ) (hu : u ∈ annihil.domain) :
    annihil ⟨u, hu⟩ ∈ FiniteParticleSubmodule ℂ := by
  rw [mem_finiteParticleSubmodule_iff] at hu_fin ⊢
  have hpre : {n : ℕ | u (n + 1) ≠ 0}.Finite :=
    hu_fin.preimage (fun _ _ _ _ h ↦ Nat.succ.inj h)
  refine hpre.subset fun n hn h0 ↦ hn ?_
  rw [show (annihil ⟨u, hu⟩) n = annihilSector n (1 : ℂ) (u (n + 1)) from rfl, h0, map_zero]

private lemma create_mem_finiteParticleSubmodule {u : SymFock ℂ}
    (hu_fin : u ∈ FiniteParticleSubmodule ℂ) (hu : u ∈ create.domain) :
    create ⟨u, hu⟩ ∈ FiniteParticleSubmodule ℂ := by
  rw [mem_finiteParticleSubmodule_iff] at hu_fin ⊢
  refine (hu_fin.image Nat.succ).subset fun m hm ↦ ?_
  cases m with
  | zero =>
    exfalso
    exact hm (createOp_apply_zero (1 : ℂ) ⟨u, hu⟩)
  | succ n =>
    refine ⟨n, ?_, rfl⟩
    intro h0
    apply hm
    rw [show (create ⟨u, hu⟩) (n + 1) = createSector n (1 : ℂ) (u n) from rfl, h0, map_zero]

/-- `jcFiniteDomain` is invariant under `jcHamiltonian δ lam`. -/
theorem jcHamiltonian_mem_jcFiniteDomain (δ lam : ℝ) {ψ : JCHilbert}
    (hψ : ψ ∈ jcFiniteDomain) :
    jcHamiltonian δ lam ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩ ∈ jcFiniteDomain := by
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu_fin : u ∈ FiniteParticleSubmodule ℂ := hψ.1
  have hv_fin : v ∈ FiniteParticleSubmodule ℂ := hψ.2
  have hu : u ∈ numOp.domain := finiteParticleSubmodule_le_numOp_domain hu_fin
  have hv : v ∈ numOp.domain := finiteParticleSubmodule_le_numOp_domain hv_fin
  change jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩ ∈ jcFiniteDomain
  rw [jcHamiltonian_apply δ lam hu hv, mem_jcFiniteDomain_iff, jcMk_fst, jcMk_snd]
  refine ⟨?_, ?_⟩
  · refine (FiniteParticleSubmodule ℂ).add_mem ?_
      ((FiniteParticleSubmodule ℂ).smul_mem _
        (annihil_mem_finiteParticleSubmodule hv_fin (numOp_domain_le_annihil_domain hv)))
    refine (FiniteParticleSubmodule ℂ).add_mem ?_
      ((FiniteParticleSubmodule ℂ).smul_mem _ hu_fin)
    exact (FiniteParticleSubmodule ℂ).add_mem (numOp_mem_finiteParticleSubmodule hu_fin hu) hu_fin
  · refine (FiniteParticleSubmodule ℂ).sub_mem ?_
      ((FiniteParticleSubmodule ℂ).smul_mem _ hv_fin)
    exact (FiniteParticleSubmodule ℂ).add_mem
      ((FiniteParticleSubmodule ℂ).smul_mem _
        (create_mem_finiteParticleSubmodule hu_fin (numOp_domain_le_create_domain hu)))
      (numOp_mem_finiteParticleSubmodule hv_fin hv)

/-- `jcFiniteDomain` is invariant under `jcPartnerHamiltonian k δ lam hcond`. -/
theorem jcPartnerHamiltonian_mem_jcFiniteDomain (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) {ψ : JCHilbert} (hψ : ψ ∈ jcFiniteDomain) :
    jcPartnerHamiltonian k δ lam hcond ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩ ∈ jcFiniteDomain := by
  have hadd := jcPartnerHamiltonian_eq_jcHamiltonian_add k δ lam hcond
    ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩
  change jcPartnerHamiltonian k δ lam hcond
    (⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩ : jcDomain) ∈ jcFiniteDomain
  rw [hadd]
  exact jcFiniteDomain.add_mem (jcHamiltonian_mem_jcFiniteDomain _ lam hψ)
    (jcFiniteDomain.smul_mem _ hψ)

/-- `jcFiniteDomain` is invariant under `intertwiningOp δ lam`. -/
theorem intertwiningOp_mem_jcFiniteDomain (δ lam : ℝ) {ψ : JCHilbert}
    (hψ : ψ ∈ jcFiniteDomain) :
    intertwiningOp δ lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩ ∈ jcFiniteDomain := by
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu_fin : u ∈ FiniteParticleSubmodule ℂ := hψ.1
  have hv_fin : v ∈ FiniteParticleSubmodule ℂ := hψ.2
  have hu : u ∈ annihil.domain := (jcFiniteDomain_le_annihil_domain hψ).1
  have hv : v ∈ annihil.domain := (jcFiniteDomain_le_annihil_domain hψ).2
  change intertwiningOp δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩ ∈ jcFiniteDomain
  rw [intertwiningOp_apply δ lam hu hv, mem_jcFiniteDomain_iff, jcMk_fst, jcMk_snd]
  exact ⟨annihil_mem_finiteParticleSubmodule hu_fin hu,
    (FiniteParticleSubmodule ℂ).add_mem
      ((FiniteParticleSubmodule ℂ).smul_mem _ hu_fin)
      (annihil_mem_finiteParticleSubmodule hv_fin hv)⟩

/-! ### 3. Intertwining Law $L H_{\mathrm{JC}} = \tilde H_{\mathrm{JC}}^{(1)} L$ -/

private lemma annihil_numOp_eq_numOp_annihil_add {u : SymFock ℂ} (hu : u ∈ numOp.domain)
    (hu_nu : numOp ⟨u, hu⟩ ∈ annihil.domain)
    (hau_nu : annihil ⟨u, numOp_domain_le_annihil_domain hu⟩ ∈ numOp.domain) :
    annihil ⟨numOp ⟨u, hu⟩, hu_nu⟩ =
      numOp ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩, hau_nu⟩ +
        annihil ⟨u, numOp_domain_le_annihil_domain hu⟩ := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [lp.coeFn_add, Pi.add_apply]
  rw [show (annihil ⟨numOp ⟨u, hu⟩, hu_nu⟩) n = annihilSector n (1 : ℂ) ((numOp ⟨u, hu⟩) (n + 1))
      from rfl,
    show (numOp ⟨u, hu⟩) (n + 1) = ((n + 1 : ℕ) : ℂ) • u (n + 1) from
      numberOp_apply ⟨u, hu⟩ (n + 1),
    show (numOp ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩, hau_nu⟩) n =
      (n : ℂ) • (annihil ⟨u, numOp_domain_le_annihil_domain hu⟩) n from
      numberOp_apply ⟨annihil ⟨u, numOp_domain_le_annihil_domain hu⟩, hau_nu⟩ n,
    show (annihil ⟨u, numOp_domain_le_annihil_domain hu⟩) n =
      annihilSector n (1 : ℂ) (u (n + 1)) from rfl,
    map_smul]
  push_cast
  rw [add_smul, one_smul]

/-- Intertwining law
$L(\delta, \lambda) H_{\mathrm{JC}}(\delta, \lambda) \psi =
\tilde H_{\mathrm{JC}}^{(1)}(\delta, \lambda) L(\delta, \lambda) \psi$
for every $\psi \in \mathcal{D}(H_{\mathrm{JC}})$ whose images lie in the respective domains. -/
theorem intertwining_apply_of_mem {δ lam : ℝ} (hlam : lam ≠ 0) {ψ : JCHilbert}
    (hψ : ψ ∈ jcDomain)
    (hLH : jcHamiltonian δ lam ⟨ψ, hψ⟩ ∈ (intertwiningOp δ lam).domain)
    (hHL : intertwiningOp δ lam ⟨ψ, jcDomain_le_annihil_domain hψ⟩ ∈ jcDomain) :
    intertwiningOp δ lam ⟨jcHamiltonian δ lam ⟨ψ, hψ⟩, hLH⟩ =
      jcPartnerHamiltonian 1 δ lam (by positivity)
        ⟨intertwiningOp δ lam ⟨ψ, jcDomain_le_annihil_domain hψ⟩, hHL⟩ := by
  obtain ⟨⟨u, v⟩⟩ := ψ
  have hu : u ∈ numOp.domain := hψ.1
  have hv : v ∈ numOp.domain := hψ.2
  have hu_a : u ∈ annihil.domain := numOp_domain_le_annihil_domain hu
  have hv_a : v ∈ annihil.domain := numOp_domain_le_annihil_domain hv
  have hu_c : u ∈ create.domain := numOp_domain_le_create_domain hu
  have hLH' : jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩ ∈ (intertwiningOp δ lam).domain := hLH
  have hHL' : intertwiningOp δ lam ⟨jcMk u v, ⟨hu_a, hv_a⟩⟩ ∈ jcDomain := hHL
  rw [jcHamiltonian_apply δ lam hu hv, intertwiningOp_domain, mem_diagFieldOp_domain_iff,
    jcMk_fst, jcMk_snd] at hLH'
  rw [intertwiningOp_apply δ lam hu_a hv_a, mem_jcDomain_iff, jcMk_fst, jcMk_snd] at hHL'
  set topH : SymFock ℂ :=
    numOp ⟨u, hu⟩ + u + (δ : ℂ) • u + (lam : ℂ) • annihil ⟨v, hv_a⟩
  set botH : SymFock ℂ :=
    (lam : ℂ) • create ⟨u, hu_c⟩ + numOp ⟨v, hv⟩ - (δ : ℂ) • v
  set topL : SymFock ℂ := annihil ⟨u, hu_a⟩
  set botL : SymFock ℂ := (intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv_a⟩
  have htopH_a : topH ∈ annihil.domain := hLH'.1
  have hbotH_a : botH ∈ annihil.domain := hLH'.2
  have htopL_n : topL ∈ numOp.domain := hHL'.1
  have hbotL_n : botL ∈ numOp.domain := hHL'.2
  have hu_nu : numOp ⟨u, hu⟩ ∈ annihil.domain := by
    have hrem : u + (δ : ℂ) • u + (lam : ℂ) • annihil ⟨v, hv_a⟩ ∈ annihil.domain :=
      annihil.domain.add_mem (annihil.domain.add_mem hu_a (annihil.domain.smul_mem _ hu_a))
        (annihil.domain.smul_mem _ (annihil_mem_annihil_domain hv))
    have heq : numOp ⟨u, hu⟩ = topH - (u + (δ : ℂ) • u + (lam : ℂ) • annihil ⟨v, hv_a⟩) := by
      change numOp ⟨u, hu⟩ = (numOp ⟨u, hu⟩ + u + (δ : ℂ) • u +
        (lam : ℂ) • annihil ⟨v, hv_a⟩) - _
      abel
    rw [heq]
    exact annihil.domain.sub_mem htopH_a hrem
  have hv_nu : numOp ⟨v, hv⟩ ∈ annihil.domain := by
    have hrem : (lam : ℂ) • create ⟨u, hu_c⟩ - (δ : ℂ) • v ∈ annihil.domain :=
      annihil.domain.sub_mem (annihil.domain.smul_mem _ (create_mem_annihil_domain hu))
        (annihil.domain.smul_mem _ hv_a)
    have heq : numOp ⟨v, hv⟩ = botH - ((lam : ℂ) • create ⟨u, hu_c⟩ - (δ : ℂ) • v) := by
      change numOp ⟨v, hv⟩ =
        ((lam : ℂ) • create ⟨u, hu_c⟩ + numOp ⟨v, hv⟩ - (δ : ℂ) • v) - _
      abel
    rw [heq]
    exact annihil.domain.sub_mem hbotH_a hrem
  have hav_nu : annihil ⟨v, hv_a⟩ ∈ numOp.domain := by
    have heq : annihil ⟨v, hv_a⟩ = botL - (intertwiningK δ lam : ℂ) • u := by
      change annihil ⟨v, hv_a⟩ = ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv_a⟩) - _
      abel
    rw [heq]
    exact numOp.domain.sub_mem hbotL_n (numOp.domain.smul_mem _ hu)
  have hsub_LH : intertwiningOp δ lam ⟨jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩, hLH⟩ =
      jcMk (annihil ⟨topH, htopH_a⟩)
        ((intertwiningK δ lam : ℂ) • topH + annihil ⟨botH, hbotH_a⟩) := by
    have heq : (⟨jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩, hLH⟩ :
        (intertwiningOp δ lam).domain) = ⟨jcMk topH botH, ⟨htopH_a, hbotH_a⟩⟩ :=
      Subtype.ext (jcHamiltonian_apply δ lam hu hv)
    rw [heq, intertwiningOp_apply δ lam htopH_a hbotH_a]
  have hsub_HL : jcPartnerHamiltonian 1 δ lam (by positivity)
      ⟨intertwiningOp δ lam ⟨jcMk u v, ⟨hu_a, hv_a⟩⟩, hHL⟩ =
      jcMk
        (numOp ⟨topL, htopL_n⟩ + topL +
          (((1 : ℤ) + Real.sqrt (δ ^ 2 + (1 : ℤ) * lam ^ 2) : ℝ) : ℂ) • topL +
          (lam : ℂ) • annihil ⟨botL, numOp_domain_le_annihil_domain hbotL_n⟩)
        ((lam : ℂ) • create ⟨topL, numOp_domain_le_create_domain htopL_n⟩ +
          numOp ⟨botL, hbotL_n⟩ +
          (((1 : ℤ) - Real.sqrt (δ ^ 2 + (1 : ℤ) * lam ^ 2) : ℝ) : ℂ) • botL) := by
    have heq : (⟨intertwiningOp δ lam ⟨jcMk u v, ⟨hu_a, hv_a⟩⟩, hHL⟩ : jcDomain) =
        ⟨jcMk topL botL, ⟨htopL_n, hbotL_n⟩⟩ :=
      Subtype.ext (intertwiningOp_apply δ lam hu_a hv_a)
    exact (congrArg (jcPartnerHamiltonian 1 δ lam (by positivity)) heq).trans
      (jcPartnerHamiltonian_apply 1 δ lam (by positivity) htopL_n hbotL_n)
  change intertwiningOp δ lam ⟨jcHamiltonian δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩, hLH⟩ =
    jcPartnerHamiltonian 1 δ lam (by positivity)
      ⟨intertwiningOp δ lam ⟨jcMk u v, ⟨hu_a, hv_a⟩⟩, hHL⟩
  rw [hsub_LH, hsub_HL]
  have hatopH : annihil ⟨topH, htopH_a⟩ =
      annihil ⟨numOp ⟨u, hu⟩, hu_nu⟩ + annihil ⟨u, hu_a⟩ + (δ : ℂ) • annihil ⟨u, hu_a⟩ +
        (lam : ℂ) • annihil ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩ := by
    have hs : (⟨topH, htopH_a⟩ : annihil.domain) =
        ⟨numOp ⟨u, hu⟩, hu_nu⟩ + ⟨u, hu_a⟩ + (δ : ℂ) • ⟨u, hu_a⟩ +
          (lam : ℂ) • ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩ := Subtype.ext rfl
    rw [hs, annihil.map_add, annihil.map_add, annihil.map_add, annihil.map_smul,
      annihil.map_smul]
  have habotH : annihil ⟨botH, hbotH_a⟩ =
      (lam : ℂ) • annihil ⟨create ⟨u, hu_c⟩, create_mem_annihil_domain hu⟩ +
        annihil ⟨numOp ⟨v, hv⟩, hv_nu⟩ - (δ : ℂ) • annihil ⟨v, hv_a⟩ := by
    have hs : (⟨botH, hbotH_a⟩ : annihil.domain) =
        (lam : ℂ) • ⟨create ⟨u, hu_c⟩, create_mem_annihil_domain hu⟩ +
          ⟨numOp ⟨v, hv⟩, hv_nu⟩ - (δ : ℂ) • ⟨v, hv_a⟩ := Subtype.ext rfl
    rw [hs, annihil.map_sub, annihil.map_add, annihil.map_smul, annihil.map_smul]
  have habotL : annihil ⟨botL, numOp_domain_le_annihil_domain hbotL_n⟩ =
      (intertwiningK δ lam : ℂ) • annihil ⟨u, hu_a⟩ +
        annihil ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩ := by
    have hs : (⟨botL, numOp_domain_le_annihil_domain hbotL_n⟩ : annihil.domain) =
        (intertwiningK δ lam : ℂ) • ⟨u, hu_a⟩ +
          ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩ := Subtype.ext rfl
    rw [hs, annihil.map_add, annihil.map_smul]
  have hnbotL : numOp ⟨botL, hbotL_n⟩ =
      (intertwiningK δ lam : ℂ) • numOp ⟨u, hu⟩ + numOp ⟨annihil ⟨v, hv_a⟩, hav_nu⟩ := by
    have hs : (⟨botL, hbotL_n⟩ : numOp.domain) =
        (intertwiningK δ lam : ℂ) • ⟨u, hu⟩ + ⟨annihil ⟨v, hv_a⟩, hav_nu⟩ := Subtype.ext rfl
    rw [hs, numOp.map_add, numOp.map_smul]
  have hR : Real.sqrt (δ ^ 2 + (1 : ℤ) * lam ^ 2) = Real.sqrt (δ ^ 2 + lam ^ 2) := by
    simp
  have hK1 : ((Real.sqrt (δ ^ 2 + lam ^ 2) + lam * intertwiningK δ lam : ℝ) : ℂ) =
      (δ : ℂ) := by
    rw [realSqrt_add_lam_mul_intertwiningK hlam]
  have hK2 : ((intertwiningK δ lam * (δ + Real.sqrt (δ ^ 2 + lam ^ 2)) + lam : ℝ) : ℂ) = 0 := by
    rw [intertwiningK_mul_add hlam, neg_add_cancel, Complex.ofReal_zero]
  apply jcHilbert_ext
  · rw [jcMk_fst, jcMk_fst, hatopH, annihil_numOp_eq_numOp_annihil_add hu hu_nu htopL_n, habotL]
    change numOp ⟨topL, htopL_n⟩ + topL + topL + (δ : ℂ) • topL +
        (lam : ℂ) • annihil ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩ =
      numOp ⟨topL, htopL_n⟩ + topL +
        (((1 : ℤ) + Real.sqrt (δ ^ 2 + (1 : ℤ) * lam ^ 2) : ℝ) : ℂ) • topL +
        (lam : ℂ) • ((intertwiningK δ lam : ℂ) • topL +
          annihil ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩)
    rw [hR]
    have hcoeff : (δ : ℂ) + 1 =
        (((1 : ℤ) + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) +
          (lam : ℂ) * (intertwiningK δ lam : ℂ) := by
      push_cast
      have hsub := congrArg (Complex.ofRealHom) (@realSqrt_add_lam_mul_intertwiningK δ lam hlam)
      simp only [map_add, map_mul] at hsub
      linear_combination -hsub
    have hdiff : (numOp ⟨topL, htopL_n⟩ + topL + topL + (δ : ℂ) • topL +
        (lam : ℂ) • annihil ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩) -
        (numOp ⟨topL, htopL_n⟩ + topL +
          (((1 : ℤ) + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • topL +
          (lam : ℂ) • ((intertwiningK δ lam : ℂ) • topL +
            annihil ⟨annihil ⟨v, hv_a⟩, annihil_mem_annihil_domain hv⟩)) = 0 := by
      have hsub : ((((1 : ℤ) + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) +
          (lam : ℂ) * (intertwiningK δ lam : ℂ) - ((δ : ℂ) + 1)) = 0 := by
        rw [← hcoeff, sub_self]
      calc _ = -((((1 : ℤ) + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) +
            (lam : ℂ) * (intertwiningK δ lam : ℂ) - ((δ : ℂ) + 1)) • topL := by module
        _ = 0 := by rw [hsub, neg_zero, zero_smul]
    exact sub_eq_zero.mp hdiff
  · rw [jcMk_snd, jcMk_snd, habotH, hnbotL, annihil_create_eq_numOp_add_one hu,
      annihil_numOp_eq_numOp_annihil_add hv hv_nu hav_nu]
    have hca : create ⟨topL, numOp_domain_le_create_domain htopL_n⟩ = numOp ⟨u, hu⟩ :=
      create_annihil_eq_numOp hu
    rw [hca, hR]
    change (intertwiningK δ lam : ℂ) •
        (numOp ⟨u, hu⟩ + u + (δ : ℂ) • u + (lam : ℂ) • annihil ⟨v, hv_a⟩) +
        ((lam : ℂ) • (numOp ⟨u, hu⟩ + u) +
          (numOp ⟨annihil ⟨v, hv_a⟩, hav_nu⟩ + annihil ⟨v, hv_a⟩) -
          (δ : ℂ) • annihil ⟨v, hv_a⟩) =
      (lam : ℂ) • numOp ⟨u, hu⟩ +
        ((intertwiningK δ lam : ℂ) • numOp ⟨u, hu⟩ + numOp ⟨annihil ⟨v, hv_a⟩, hav_nu⟩) +
        (((1 : ℤ) - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) •
          ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv_a⟩)
    have hcu : (intertwiningK δ lam : ℂ) * (1 + (δ : ℂ)) + (lam : ℂ) -
        (((1 : ℤ) - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) * (intertwiningK δ lam : ℂ) = 0 := by
      norm_cast
      linear_combination @intertwiningK_mul_add δ lam hlam
    have hcv : (intertwiningK δ lam : ℂ) * (lam : ℂ) + 1 - (δ : ℂ) -
        (((1 : ℤ) - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) = 0 := by
      norm_cast
      linear_combination @realSqrt_add_lam_mul_intertwiningK δ lam hlam
    have hdiff : ((intertwiningK δ lam : ℂ) •
          (numOp ⟨u, hu⟩ + u + (δ : ℂ) • u + (lam : ℂ) • annihil ⟨v, hv_a⟩) +
          ((lam : ℂ) • (numOp ⟨u, hu⟩ + u) +
            (numOp ⟨annihil ⟨v, hv_a⟩, hav_nu⟩ + annihil ⟨v, hv_a⟩) -
            (δ : ℂ) • annihil ⟨v, hv_a⟩)) -
        ((lam : ℂ) • numOp ⟨u, hu⟩ +
          ((intertwiningK δ lam : ℂ) • numOp ⟨u, hu⟩ + numOp ⟨annihil ⟨v, hv_a⟩, hav_nu⟩) +
          (((1 : ℤ) - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) •
            ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv_a⟩)) = 0 := by
      calc _ = ((intertwiningK δ lam : ℂ) * (1 + (δ : ℂ)) + (lam : ℂ) -
              (((1 : ℤ) - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) *
                (intertwiningK δ lam : ℂ)) • u +
            ((intertwiningK δ lam : ℂ) * (lam : ℂ) + 1 - (δ : ℂ) -
              (((1 : ℤ) - Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ)) • annihil ⟨v, hv_a⟩ := by
            module
        _ = 0 := by rw [hcu, hcv, zero_smul, zero_smul, add_zero]
    exact sub_eq_zero.mp hdiff

/-- Intertwining law on the invariant finite-particle core `jcFiniteDomain`. -/
theorem intertwining_apply_jcFiniteDomain (δ lam : ℝ) (hlam : lam ≠ 0) {ψ : JCHilbert}
    (hψ : ψ ∈ jcFiniteDomain) :
    intertwiningOp δ lam
        ⟨jcHamiltonian δ lam ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩,
          jcFiniteDomain_le_annihil_domain (jcHamiltonian_mem_jcFiniteDomain δ lam hψ)⟩ =
      jcPartnerHamiltonian 1 δ lam (by positivity)
        ⟨intertwiningOp δ lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
          jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain δ lam hψ)⟩ :=
  intertwining_apply_of_mem hlam (jcFiniteDomain_le_jcDomain hψ)
    (jcFiniteDomain_le_annihil_domain (jcHamiltonian_mem_jcFiniteDomain δ lam hψ))
    (jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain δ lam hψ))

/-- Iterative $k \to k + 1$ SUSY partner intertwining law on `jcFiniteDomain` (Eq. 2.14):
$L(\sqrt{\delta^2 + k\lambda^2}, \lambda) H_{\mathrm{JC}}^{(k)}(\delta, \lambda) \psi =
H_{\mathrm{JC}}^{(k+1)}(\delta, \lambda) L(\sqrt{\delta^2 + k\lambda^2}, \lambda) \psi$. -/
theorem intertwining_partner_succ_jcFiniteDomain (k : ℤ) (δ lam : ℝ) (hlam : lam ≠ 0)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (hcond1 : 0 ≤ δ ^ 2 + (k + 1 : ℤ) * lam ^ 2)
    {ψ : JCHilbert} (hψ : ψ ∈ jcFiniteDomain) :
    intertwiningOp (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
        ⟨jcPartnerHamiltonian k δ lam hcond ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩,
          jcFiniteDomain_le_annihil_domain
            (jcPartnerHamiltonian_mem_jcFiniteDomain k δ lam hcond hψ)⟩ =
      jcPartnerHamiltonian (k + 1) δ lam hcond1
        ⟨intertwiningOp (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
            ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
          jcFiniteDomain_le_jcDomain
            (intertwiningOp_mem_jcFiniteDomain (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam hψ)⟩ := by
  set Δk : ℝ := Real.sqrt (δ ^ 2 + k * lam ^ 2)
  have hH_dom :
      jcHamiltonian Δk lam ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩ ∈
        (intertwiningOp Δk lam).domain :=
    jcFiniteDomain_le_annihil_domain (jcHamiltonian_mem_jcFiniteDomain Δk lam hψ)
  have hψ_dom : ψ ∈ (intertwiningOp Δk lam).domain := jcFiniteDomain_le_annihil_domain hψ
  have hlhs_dom :
      (⟨jcPartnerHamiltonian k δ lam hcond ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩,
          jcFiniteDomain_le_annihil_domain
            (jcPartnerHamiltonian_mem_jcFiniteDomain k δ lam hcond hψ)⟩ :
          (intertwiningOp Δk lam).domain) =
        ⟨jcHamiltonian Δk lam ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩, hH_dom⟩ +
          (k : ℂ) • ⟨ψ, hψ_dom⟩ :=
    Subtype.ext (jcPartnerHamiltonian_eq_jcHamiltonian_add k δ lam hcond
      ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩)
  have hlhs :
      intertwiningOp Δk lam
          ⟨jcPartnerHamiltonian k δ lam hcond ⟨ψ, jcFiniteDomain_le_jcDomain hψ⟩,
            jcFiniteDomain_le_annihil_domain
              (jcPartnerHamiltonian_mem_jcFiniteDomain k δ lam hcond hψ)⟩ =
        jcPartnerHamiltonian 1 Δk lam (by positivity)
            ⟨intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
              jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain Δk lam hψ)⟩ +
          (k : ℂ) • intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩ := by
    rw [hlhs_dom, (intertwiningOp Δk lam).map_add, (intertwiningOp Δk lam).map_smul,
      intertwining_apply_jcFiniteDomain Δk lam hlam hψ]
  have hrhs :
      jcPartnerHamiltonian (k + 1) δ lam hcond1
          ⟨intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
            jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain Δk lam hψ)⟩ =
        (k : ℂ) • intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩ +
          jcPartnerHamiltonian 1 Δk lam (by positivity)
            ⟨intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
              jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain Δk lam hψ)⟩ := by
    have heq :
        jcPartnerHamiltonian (k + 1) δ lam hcond1
            ⟨intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
              jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain Δk lam hψ)⟩ =
          (((k : ℂ) • ContinuousLinearMap.id ℂ JCHilbert).toLinearMap +ᵥ
            jcPartnerHamiltonian 1 Δk lam (by positivity))
            ⟨intertwiningOp Δk lam ⟨ψ, jcFiniteDomain_le_annihil_domain hψ⟩,
              jcFiniteDomain_le_jcDomain (intertwiningOp_mem_jcFiniteDomain Δk lam hψ)⟩ :=
      by apply (LinearPMap.ext_iff.mp (jcPartnerHamiltonian_succ_eq k δ lam hcond hcond1)).2
    refine heq.trans ?_
    rw [LinearPMap.vadd_apply]
    rfl
  exact hlhs.trans ((add_comm _ _).trans hrhs.symm)

/-! ### 4. Ground-State Annihilation, Eigenbasis Action, and Exact Kernel -/

/-- Every Jaynes-Cummings eigenstate `jcEigenvec δ lam i` lies in `(intertwiningOp δ lam).domain`.
-/
theorem jcEigenvec_mem_intertwiningOp_domain (δ lam : ℝ) (i : Option (ℕ × Bool)) :
    jcEigenvec δ lam i ∈ (intertwiningOp δ lam).domain :=
  jcDomain_le_annihil_domain (jcEigenvec_mem_jcDomain δ lam i)

/-- The intertwining operator annihilates the ground state `ketGround 0 = |g⟩ ⊗ |0⟩`. -/
theorem intertwiningOp_ketGround_zero (δ lam : ℝ) :
    intertwiningOp δ lam ⟨ketGround 0,
      ⟨numOp_domain_le_annihil_domain numOp.domain.zero_mem,
        fockState_mem_annihil_domain 0⟩⟩ = 0 := by
  have heq : (⟨ketGround 0, ⟨numOp_domain_le_annihil_domain numOp.domain.zero_mem,
      fockState_mem_annihil_domain 0⟩⟩ : (intertwiningOp δ lam).domain) =
      ⟨jcMk 0 (fockState 0), ⟨annihil.domain.zero_mem, fockState_mem_annihil_domain 0⟩⟩ :=
    Subtype.ext (ketGround_def 0)
  rw [heq, intertwiningOp_apply δ lam annihil.domain.zero_mem (fockState_mem_annihil_domain 0),
    show annihil ⟨0, annihil.domain.zero_mem⟩ = 0 from annihil.map_zero,
    annihil_fockState_zero, smul_zero, add_zero, jcMk_zero]

private lemma annihil_real_smul_fockState_zero (r : ℝ)
    (hmem : ((r : ℝ) : ℂ) • fockState 0 ∈ annihil.domain) :
    annihil ⟨((r : ℝ) : ℂ) • fockState 0, hmem⟩ = 0 := by
  have hs : (⟨((r : ℝ) : ℂ) • fockState 0, hmem⟩ : annihil.domain) =
      ((r : ℝ) : ℂ) • ⟨fockState 0, fockState_mem_annihil_domain 0⟩ := rfl
  rw [hs, annihil.map_smul, annihil_fockState_zero, smul_zero]

private lemma annihil_real_smul_fockState_succ (r : ℝ) (n : ℕ)
    (hmem : ((r : ℝ) : ℂ) • fockState (n + 1) ∈ annihil.domain) :
    annihil ⟨((r : ℝ) : ℂ) • fockState (n + 1), hmem⟩ =
      ((r * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockState n := by
  have hs : (⟨((r : ℝ) : ℂ) • fockState (n + 1), hmem⟩ : annihil.domain) =
      ((r : ℝ) : ℂ) • ⟨fockState (n + 1), fockState_mem_annihil_domain (n + 1)⟩ := rfl
  rw [hs, annihil.map_smul, annihil_fockState_succ, smul_smul]
  push_cast; rfl

/-- The intertwining operator annihilates the first excited eigenstate $\Psi_1^+$
when $\lambda \ne 0$. -/
theorem intertwiningOp_jcEigenvec_one_true {δ lam : ℝ} (hlam : lam ≠ 0) :
    intertwiningOp δ lam ⟨jcEigenvec δ lam (some (0, true)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (0, true))⟩ = 0 := by
  set u := ((δ + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) • fockState 0
  set v := ((lam : ℝ) : ℂ) • fockState 1
  have hu : u ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain 0)
  have hv : v ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain 1)
  have heq : (⟨jcEigenvec δ lam (some (0, true)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (0, true))⟩ :
      (intertwiningOp δ lam).domain) = ⟨jcMk u v, ⟨hu, hv⟩⟩ := by
    refine Subtype.ext ?_
    change jcEigenvec δ lam (some (0, true)) = jcMk u v
    rw [jcEigenvec_some_true]
    simp only [Nat.cast_zero, zero_add, one_mul, Real.sqrt_one, u, v]
  rw [heq, intertwiningOp_apply δ lam hu hv, annihil_real_smul_fockState_zero _ hu,
    annihil_real_smul_fockState_succ _ 0 hv, smul_smul, ← add_smul]
  have hc : (intertwiningK δ lam : ℂ) * ((δ + Real.sqrt (δ ^ 2 + lam ^ 2) : ℝ) : ℂ) +
      ((lam * Real.sqrt (((0 : ℕ) : ℝ) + 1) : ℝ) : ℂ) = 0 := by
    rw [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
    norm_cast
    linear_combination @intertwiningK_mul_add δ lam hlam
  rw [hc, zero_smul, jcMk_zero]

/-- For every integer step $k$, the intertwining operator
$L(\sqrt{\delta^2 + k\lambda^2}, \lambda)$ annihilates the first excited partner eigenstate
$\tilde\Psi_1^+$ when $\lambda \ne 0$. -/
theorem intertwiningOp_partnerEigenvec_one_true (k : ℤ) (δ lam : ℝ) (hlam : lam ≠ 0) :
    intertwiningOp (Real.sqrt (δ ^ 2 + k * lam ^ 2)) lam
      ⟨partnerEigenvec k δ lam (some (0, true)),
        jcDomain_le_annihil_domain
          (partnerEigenvec_mem_jcDomain k δ lam (some (0, true)))⟩ = 0 := by
  set Δk : ℝ := Real.sqrt (δ ^ 2 + k * lam ^ 2)
  obtain ⟨c₁, _, hc₁⟩ :=
    partnerEigenvec_eq_smul_partnerBasis_of_lam_ne_zero (k := k) (δ := δ) hlam (some (0, true))
  obtain ⟨c₂, hc₂_ne, hc₂⟩ :=
    jcEigenvec_eq_smul_dressedVec_of_lam_ne_zero (Δ := Δk) hlam (some (0, true))
  rw [coe_partnerBasis] at hc₁
  have hvec :
      partnerEigenvec k δ lam (some (0, true)) =
        ((c₁ * c₂⁻¹ : ℝ) : ℂ) • jcEigenvec Δk lam (some (0, true)) := by
    rw [hc₁, hc₂, smul_smul]
    congr 1
    push_cast
    rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc₂_ne), mul_one]
  have hsub :
      (⟨partnerEigenvec k δ lam (some (0, true)),
          jcDomain_le_annihil_domain
            (partnerEigenvec_mem_jcDomain k δ lam (some (0, true)))⟩ :
          (intertwiningOp Δk lam).domain) =
        ((c₁ * c₂⁻¹ : ℝ) : ℂ) •
          ⟨jcEigenvec Δk lam (some (0, true)),
            jcEigenvec_mem_intertwiningOp_domain Δk lam (some (0, true))⟩ :=
    Subtype.ext hvec
  rw [hsub, (intertwiningOp Δk lam).map_smul, intertwiningOp_jcEigenvec_one_true hlam, smul_zero]

/-- On the lower first-block eigenstate $\Psi_1^-$, $L(\delta, \lambda) \Psi_1^- =
\lambda (K^2 + 1) \tilde\Psi_0^-$ is a nonzero multiple of the partner ground state. -/
theorem intertwiningOp_jcEigenvec_one_false {δ lam : ℝ} (hlam : lam ≠ 0) :
    intertwiningOp δ lam ⟨jcEigenvec δ lam (some (0, false)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (0, false))⟩ =
      ((lam * (intertwiningK δ lam ^ 2 + 1) : ℝ) : ℂ) • partnerEigenvec 1 δ lam none := by
  set R₁ := Real.sqrt (δ ^ 2 + lam ^ 2)
  set u := ((δ - R₁ : ℝ) : ℂ) • fockState 0
  set v := ((lam : ℝ) : ℂ) • fockState 1
  have hu : u ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain 0)
  have hv : v ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain 1)
  have heq : (⟨jcEigenvec δ lam (some (0, false)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (0, false))⟩ :
      (intertwiningOp δ lam).domain) = ⟨jcMk u v, ⟨hu, hv⟩⟩ := by
    refine Subtype.ext ?_
    change jcEigenvec δ lam (some (0, false)) = jcMk u v
    rw [jcEigenvec_some_false]
    simp only [Nat.cast_zero, zero_add, one_mul, Real.sqrt_one, u, v, R₁]
  rw [heq, intertwiningOp_apply δ lam hu hv, annihil_real_smul_fockState_zero _ hu,
    annihil_real_smul_fockState_succ _ 0 hv, smul_smul, ← add_smul,
    partnerEigenvec_none, ketGround_def, jcMk_smul, smul_zero]
  congr 2
  rw [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]
  norm_cast
  rw [intertwiningK_def]
  dsimp only [R₁]
  field_simp [hlam]

/-- Action of $L(\delta, \lambda)$ on the upper eigenstates $\Psi_{n+2}^+$ for $n \ge 0$. -/
theorem intertwiningOp_jcEigenvec_succ_succ_true {δ lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    intertwiningOp δ lam ⟨jcEigenvec δ lam (some (n + 1, true)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (n + 1, true))⟩ =
      ((((δ + Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2)) *
          Real.sqrt ((n : ℝ) + 1) /
          (Real.sqrt (δ ^ 2 + lam ^ 2) +
            Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2)) : ℝ) : ℂ)) •
        partnerEigenvec 1 δ lam (some (n, true)) := by
  set R₁ := Real.sqrt (δ ^ 2 + lam ^ 2)
  set Rₙ := Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2)
  set u := ((δ + Rₙ : ℝ) : ℂ) • fockState (n + 1)
  set v := ((Real.sqrt ((n : ℝ) + 2) * lam : ℝ) : ℂ) • fockState (n + 2)
  have hu : u ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain (n + 1))
  have hv : v ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain (n + 2))
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have heq : (⟨jcEigenvec δ lam (some (n + 1, true)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (n + 1, true))⟩ :
      (intertwiningOp δ lam).domain) = ⟨jcMk u v, ⟨hu, hv⟩⟩ := by
    refine Subtype.ext ?_
    change jcEigenvec δ lam (some (n + 1, true)) = jcMk u v
    rw [jcEigenvec_some_true, hcast]
  rw [heq, intertwiningOp_apply δ lam hu hv, annihil_real_smul_fockState_succ _ n hu,
    annihil_real_smul_fockState_succ _ (n + 1) hv,
    partnerEigenvec_some_true (by positivity) n, jcMk_smul]
  have hR₁_pos : 0 < R₁ := Real.sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hlam])
  have hRₙ_pos : 0 < Rₙ := Real.sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hlam])
  have hden : R₁ + Rₙ ≠ 0 := by linarith
  have hR₁2 : R₁ ^ 2 = δ ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hRₙ2 : Rₙ ^ 2 = δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hsq1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
  apply jcHilbert_ext
  · simp only [jcMk_fst, smul_smul]
    congr 1
    norm_cast
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, one_mul]
    change (δ + Rₙ) * Real.sqrt ((n : ℝ) + 1) =
      ((δ + Rₙ) * Real.sqrt ((n : ℝ) + 1) / (R₁ + Rₙ)) * (R₁ + Rₙ)
    field_simp [hden]
  · simp only [jcMk_snd, u, smul_smul, ← add_smul]
    congr 1
    norm_cast
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      mul_assoc, mul_comm lam (Real.sqrt ((n : ℝ) + 2)), ← mul_assoc, ← sq, hsq2]
    change intertwiningK δ lam * (δ + Rₙ) + ((n : ℝ) + 2) * lam =
      ((δ + Rₙ) * Real.sqrt ((n : ℝ) + 1) / (R₁ + Rₙ)) * (Real.sqrt ((n : ℝ) + 1) * lam)
    rw [intertwiningK_def]
    change (δ - R₁) / lam * (δ + Rₙ) + ((n : ℝ) + 2) * lam =
      ((δ + Rₙ) * Real.sqrt ((n : ℝ) + 1) / (R₁ + Rₙ)) * (Real.sqrt ((n : ℝ) + 1) * lam)
    field_simp [hlam, hden]
    linear_combination -(δ + Rₙ) * hR₁2 + (δ - R₁) * hRₙ2 - (δ + Rₙ) * lam ^ 2 * hsq1

/-- Action of $L(\delta, \lambda)$ on the lower eigenstates $\Psi_{n+2}^-$ for $n \ge 0$. -/
theorem intertwiningOp_jcEigenvec_succ_succ_false {δ lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    intertwiningOp δ lam ⟨jcEigenvec δ lam (some (n + 1, false)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (n + 1, false))⟩ =
      ((((δ - Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2)) *
          Real.sqrt ((n : ℝ) + 1) /
          (Real.sqrt (δ ^ 2 + lam ^ 2) -
            Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2)) : ℝ) : ℂ)) •
        partnerEigenvec 1 δ lam (some (n, false)) := by
  set R₁ := Real.sqrt (δ ^ 2 + lam ^ 2)
  set Rₙ := Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2)
  set u := ((δ - Rₙ : ℝ) : ℂ) • fockState (n + 1)
  set v := ((Real.sqrt ((n : ℝ) + 2) * lam : ℝ) : ℂ) • fockState (n + 2)
  have hu : u ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain (n + 1))
  have hv : v ∈ annihil.domain := annihil.domain.smul_mem _ (fockState_mem_annihil_domain (n + 2))
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have heq : (⟨jcEigenvec δ lam (some (n + 1, false)),
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (n + 1, false))⟩ :
      (intertwiningOp δ lam).domain) = ⟨jcMk u v, ⟨hu, hv⟩⟩ := by
    refine Subtype.ext ?_
    change jcEigenvec δ lam (some (n + 1, false)) = jcMk u v
    rw [jcEigenvec_some_false, hcast]
  rw [heq, intertwiningOp_apply δ lam hu hv, annihil_real_smul_fockState_succ _ n hu,
    annihil_real_smul_fockState_succ _ (n + 1) hv,
    partnerEigenvec_some_false (by positivity) n, jcMk_smul]
  have hlt : R₁ < Rₙ := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_ne_zero hlam])
  have hden : R₁ - Rₙ ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hR₁2 : R₁ ^ 2 = δ ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hRₙ2 : Rₙ ^ 2 = δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hsq1 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
  apply jcHilbert_ext
  · simp only [jcMk_fst, smul_smul]
    congr 1
    norm_cast
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, one_mul]
    change (δ - Rₙ) * Real.sqrt ((n : ℝ) + 1) =
      ((δ - Rₙ) * Real.sqrt ((n : ℝ) + 1) / (R₁ - Rₙ)) * (R₁ - Rₙ)
    field_simp [hden]
  · simp only [jcMk_snd, u, smul_smul, ← add_smul]
    congr 1
    norm_cast
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      mul_assoc, mul_comm lam (Real.sqrt ((n : ℝ) + 2)), ← mul_assoc, ← sq, hsq2]
    change intertwiningK δ lam * (δ - Rₙ) + ((n : ℝ) + 2) * lam =
      ((δ - Rₙ) * Real.sqrt ((n : ℝ) + 1) / (R₁ - Rₙ)) * (Real.sqrt ((n : ℝ) + 1) * lam)
    rw [intertwiningK_def]
    change (δ - R₁) / lam * (δ - Rₙ) + ((n : ℝ) + 2) * lam =
      ((δ - Rₙ) * Real.sqrt ((n : ℝ) + 1) / (R₁ - Rₙ)) * (Real.sqrt ((n : ℝ) + 1) * lam)
    field_simp [hlam, hden]
    linear_combination -(δ - Rₙ) * hR₁2 + (δ - R₁) * hRₙ2 - (δ - Rₙ) * lam ^ 2 * hsq1

/-- Every upper-block eigenstate $\Psi_{n+2}^b$ ($n \ge 0$, $b \in \mathrm{Bool}$) is mapped by
$L(\delta, \lambda)$ to a nonzero real scalar multiple of $\tilde\Psi_{n+1}^b$ when
$\lambda \ne 0$. -/
theorem intertwiningOp_jcEigenvec_succ_succ {δ lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) (b : Bool) :
    ∃ c : ℝ, c ≠ 0 ∧
      intertwiningOp δ lam ⟨jcEigenvec δ lam (some (n + 1, b)),
        jcEigenvec_mem_intertwiningOp_domain δ lam (some (n + 1, b))⟩ =
        (c : ℂ) • partnerEigenvec 1 δ lam (some (n, b)) := by
  have hsqn1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hR₁_pos : 0 < Real.sqrt (δ ^ 2 + lam ^ 2) :=
    Real.sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hlam])
  have hRₙ_pos : 0 < Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2) :=
    Real.sqrt_pos.mpr (by positivity [sq_pos_of_ne_zero hlam])
  have habs : |δ| < Real.sqrt (δ ^ 2 + ((n : ℝ) + 2) * lam ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith [sq_pos_of_ne_zero hlam])
  cases b
  · refine ⟨_, div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (abs_lt.mp habs).2.ne) hsqn1.ne')
        (sub_ne_zero.mpr (Real.sqrt_lt_sqrt (by positivity)
          (by nlinarith [sq_pos_of_ne_zero hlam])).ne),
      intertwiningOp_jcEigenvec_succ_succ_false hlam n⟩
  · refine ⟨_, div_ne_zero (mul_ne_zero (by linarith [(abs_lt.mp habs).1]) hsqn1.ne')
        (by linarith),
      intertwiningOp_jcEigenvec_succ_succ_true hlam n⟩

private lemma symSector_succ_eq_zero_of_annihilSector_eq_zero {m : ℕ} {x : SymSector ℂ (m + 1)}
    (hx : annihilSector m (1 : ℂ) x = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := symSector_eq_smul_symPow_one (m + 1) x
  rw [map_smul, annihilSector_symPow, show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 by simp, mul_one,
    smul_smul] at hx
  have hpow : symPow m (1 : ℂ) ≠ 0 := by
    intro h0
    have hn := norm_symPow m (1 : ℂ)
    rw [h0, norm_zero, norm_one, one_pow] at hn
    exact one_ne_zero hn.symm
  have hc0 : c * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) = 0 :=
    (smul_eq_zero.mp hx).resolve_right hpow
  have hsq : ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [(mul_eq_zero.mp hc0).resolve_right hsq, zero_smul]

/-- Exact two-dimensional kernel characterization for `intertwiningOp δ lam` when
$\lambda \ne 0$: $\ker L(\delta, \lambda) = \mathrm{span}\{\Psi_0^-, \Psi_1^+\}$. -/
theorem ker_intertwiningOp {δ lam : ℝ} (hlam : lam ≠ 0) (ψ : (intertwiningOp δ lam).domain) :
    intertwiningOp δ lam ψ = 0 ↔
      (ψ : JCHilbert) ∈ Submodule.span ℂ
        ({jcEigenvec δ lam none, jcEigenvec δ lam (some (0, true))} : Set JCHilbert) := by
  constructor
  · intro hker
    rcases ψ with ⟨⟨⟨u, v⟩⟩, hdom⟩
    have hu : u ∈ annihil.domain := hdom.1
    have hv : v ∈ annihil.domain := hdom.2
    change intertwiningOp δ lam ⟨jcMk u v, ⟨hu, hv⟩⟩ = 0 at hker
    rw [intertwiningOp_apply δ lam hu hv] at hker
    have hau : annihil ⟨u, hu⟩ = 0 := congrArg (fun z ↦ (WithLp.ofLp z).1) hker
    have hav : (intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv⟩ = 0 :=
      congrArg (fun z ↦ (WithLp.ofLp z).2) hker
    have hu_succ : ∀ m : ℕ, u (m + 1) = 0 := fun m ↦ by
      apply symSector_succ_eq_zero_of_annihilSector_eq_zero
      change (annihil ⟨u, hu⟩) m = 0
      rw [hau]; rfl
    obtain ⟨c₀, hc₀⟩ := symSector_eq_smul_symPow_one 0 (u 0)
    have hu_eq : u = c₀ • fockState 0 := by
      refine lp.ext (funext fun m ↦ ?_)
      cases m with
      | zero => rw [hc₀, lp.coeFn_smul, Pi.smul_apply, fockState_apply_same]
      | succ m =>
        rw [hu_succ m, lp.coeFn_smul, Pi.smul_apply,
          fockState_apply_of_ne (Nat.succ_ne_zero m), smul_zero]
    have hv_succ : ∀ m : ℕ, v (m + 2) = 0 := fun m ↦ by
      apply symSector_succ_eq_zero_of_annihilSector_eq_zero
      have hm1 : ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv⟩) (m + 1) = 0 := by
        rw [hav]; rfl
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hu_succ m, smul_zero,
        zero_add] at hm1
      exact hm1
    obtain ⟨d₀, hd₀⟩ := symSector_eq_smul_symPow_one 0 (v 0)
    obtain ⟨c₁, hc₁⟩ := symSector_eq_smul_symPow_one 1 (v 1)
    have hc₁_eq : c₁ = -((intertwiningK δ lam : ℂ) * c₀) := by
      have h0 : ((intertwiningK δ lam : ℂ) • u + annihil ⟨v, hv⟩) 0 = 0 := by
        rw [hav]; rfl
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hc₀,
        show (annihil ⟨v, hv⟩) 0 = annihilSector 0 (1 : ℂ) (v 1) from rfl,
        hc₁, map_smul, annihilSector_symPow, show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 by simp,
        mul_one, show (Real.sqrt (((0 : ℕ) : ℝ) + 1) : ℝ) = 1 by simp, Complex.ofReal_one,
        one_smul, smul_smul, ← add_smul] at h0
      have hpow0 : symPow 0 (1 : ℂ) ≠ 0 := by
        intro hzero
        have hn := norm_symPow 0 (1 : ℂ)
        rw [hzero, norm_zero, norm_one, one_pow] at hn
        exact one_ne_zero hn.symm
      exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp h0).resolve_right hpow0)
    have hv_eq : v = d₀ • fockState 0 + (-((intertwiningK δ lam : ℂ) * c₀)) • fockState 1 := by
      refine lp.ext (funext fun m ↦ ?_)
      rcases m with _ | _ | m
      · rw [hd₀, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul,
          Pi.smul_apply, fockState_apply_same, fockState_apply_of_ne Nat.zero_ne_one,
          smul_zero, add_zero]
      · rw [hc₁, hc₁_eq, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
          lp.coeFn_smul, Pi.smul_apply]
        simp only [fockState_apply_of_ne (Nat.succ_ne_zero 0), fockState_apply_same,
          smul_zero, zero_add]
      · rw [hv_succ m, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
          lp.coeFn_smul, Pi.smul_apply, fockState_apply_of_ne (Nat.succ_ne_zero (m + 1)),
          fockState_apply_of_ne (by omega), smul_zero, smul_zero, add_zero]
    set R₁ := Real.sqrt (δ ^ 2 + lam ^ 2)
    have hsum_pos : 0 < δ + R₁ := by
      have habs : |δ| < R₁ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith [sq_pos_of_ne_zero hlam])
      linarith [(abs_lt.mp habs).1]
    have hsum_ne : ((δ + R₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
    let a : ℂ := c₀ / ((δ + R₁ : ℝ) : ℂ)
    have hdecomp : jcMk u v =
        d₀ • jcEigenvec δ lam none + a • jcEigenvec δ lam (some (0, true)) := by
      rw [jcEigenvec_none, jcEigenvec_some_true, ketGround_def, jcMk_smul, jcMk_smul, jcMk_add,
        hu_eq, hv_eq]
      apply jcHilbert_ext
      · simp only [jcMk_fst, smul_zero, zero_add, smul_smul, Nat.cast_zero, zero_add, one_mul]
        congr 1
        change c₀ = a * ((δ + R₁ : ℝ) : ℂ)
        dsimp only [a]
        rw [div_mul_cancel₀ _ hsum_ne]
      · simp only [jcMk_snd, smul_smul, zero_add]
        congr 2
        dsimp only [a]
        have hk : (intertwiningK δ lam : ℂ) * ((δ + R₁ : ℝ) : ℂ) = -(lam : ℂ) := by
          norm_cast; exact intertwiningK_mul_add hlam
        rw [show ((Real.sqrt (((0 : ℕ) : ℝ) + 1) * lam : ℝ) : ℂ) = (lam : ℂ) by simp]
        calc -((intertwiningK δ lam : ℂ) * c₀)
            = c₀ * (-((intertwiningK δ lam : ℂ) * ((δ + R₁ : ℝ) : ℂ))) /
                ((δ + R₁ : ℝ) : ℂ) := by field_simp [hsum_ne]
          _ = c₀ / ((δ + R₁ : ℝ) : ℂ) * (lam : ℂ) := by rw [hk]; ring
    change jcMk u v ∈ _
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro hspan
    rw [Submodule.mem_span_pair] at hspan
    rcases hspan with ⟨b, a, hcomb⟩
    have hdom0 : jcEigenvec δ lam none ∈ (intertwiningOp δ lam).domain :=
      jcEigenvec_mem_intertwiningOp_domain δ lam none
    have hdom1 : jcEigenvec δ lam (some (0, true)) ∈ (intertwiningOp δ lam).domain :=
      jcEigenvec_mem_intertwiningOp_domain δ lam (some (0, true))
    have heq : ψ =
        b • ⟨jcEigenvec δ lam none, hdom0⟩ + a • ⟨jcEigenvec δ lam (some (0, true)), hdom1⟩ :=
      Subtype.ext hcomb.symm
    rw [heq, (intertwiningOp δ lam).map_add, (intertwiningOp δ lam).map_smul,
      (intertwiningOp δ lam).map_smul]
    have h0 : intertwiningOp δ lam ⟨jcEigenvec δ lam none, hdom0⟩ = 0 := by
      have hs : (⟨jcEigenvec δ lam none, hdom0⟩ : (intertwiningOp δ lam).domain) =
          ⟨ketGround 0, ⟨numOp_domain_le_annihil_domain numOp.domain.zero_mem,
            fockState_mem_annihil_domain 0⟩⟩ := Subtype.ext (jcEigenvec_none δ lam)
      rw [hs, intertwiningOp_ketGround_zero]
    rw [h0, intertwiningOp_jcEigenvec_one_true hlam, smul_zero, smul_zero, add_zero]

end Papers.arxiv_2512_12647

end

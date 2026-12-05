module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero, and
Santos Richard Wieller Sanguino Bejarano, "Analyticity for Double Wall Carbon Nanotubes Modeled as
Timoshenko Beams with Kelvin-Voigt and Intermediate Damping", arXiv:2510.09865 (v1),
https://arxiv.org/abs/2510.09865v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_09865.SingleTimoshenkoDefs

/-!
# Single Timoshenko Beam Generator $\mathbb{B}_1$, Domain Density, and Dissipativity

Defines the unbounded evolution generator $\mathbb{B}_1$ (`timoshenkoOperator`) of the single
Timoshenko beam system on `TimoshenkoPhaseSpace q` under standard Lean axioms, proves density of
its domain $\mathfrak{D}(\mathbb{B}_1)$, establishes component weak inner-product identities, and
derives the exact energy dissipation law $\mathrm{Re}\,\langle \mathbb{B}_1 U, U \rangle \le 0$.

## Main declarations

* `Papers.arxiv_2510_09865.IsInTimoshenkoDomain`, `timoshenkoDomain`, `timoshenkoOperator`.
* `Papers.arxiv_2510_09865.timoshenkoOperator_vDot_mem_half_alpha`,
  `inner_phi_neumannDeriv`, `inner_timoshenkoOperator_uDot`, `inner_timoshenkoOperator_vDot`.
* `Papers.arxiv_2510_09865.dense_timoshenkoOperator_domain`,
  `re_inner_timoshenkoOperator_eq`, `re_inner_timoshenkoOperator_nonpos`.

## Source correspondence

* `NanoarXiv10102025.tex` (`arXiv:2510.09865v1`), Section 6:
  `\label{TEq1.1}`–`\label{TEq1.4}`, `\label{TNORM}`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_09865

open Filter IntervalLaplacian Set Topology
open scoped InnerProductSpace LinearPMap Real

private lemma re_inner_self_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma re_inner_conj_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  rw [← inner_conj_symm x y]; exact Complex.conj_re _

/-! ### 1. Domain $\mathfrak{D}(\mathbb{B}_1)$ and Evolution Generator $\mathbb{B}_1$ -/

/-- Domain membership predicate for the single Timoshenko generator $\mathbb{B}_1$. -/
def IsInTimoshenkoDomain (q : TimoshenkoCoefficients) (α : ℝ)
    (U : TimoshenkoPhaseSpace q) : Prop :=
  U.uDot ∈ (timoshenkoDirichletRpow q (1 / 2)).domain ∧
  U.vDot ∈ (timoshenkoNeumannRpow q (1 / 2)).domain ∧
  ∃ hv_sub : U.vDot ∈ (timoshenkoNeumannRpow q (α - 1)).domain,
    (q.κ₁ : ℂ) • (U.u : intervalL2 0 q.l) + (q.γ₁ : ℂ) • U.uDot ∈
        (timoshenkoDirichletOp q).domain ∧
      (q.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 q.l q.hl) +
          (q.γ₂ : ℂ) • timoshenkoNeumannRpow q (α - 1) ⟨U.vDot, hv_sub⟩ ∈
        (timoshenkoNeumannOp q).domain

@[simp, grind =]
theorem isInTimoshenkoDomain_iff (q : TimoshenkoCoefficients) (α : ℝ)
    (U : TimoshenkoPhaseSpace q) :
    IsInTimoshenkoDomain q α U ↔
      U.uDot ∈ (timoshenkoDirichletRpow q (1 / 2)).domain ∧
      U.vDot ∈ (timoshenkoNeumannRpow q (1 / 2)).domain ∧
      ∃ hv_sub : U.vDot ∈ (timoshenkoNeumannRpow q (α - 1)).domain,
        (q.κ₁ : ℂ) • (U.u : intervalL2 0 q.l) + (q.γ₁ : ℂ) • U.uDot ∈
            (timoshenkoDirichletOp q).domain ∧
          (q.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 q.l q.hl) +
              (q.γ₂ : ℂ) • timoshenkoNeumannRpow q (α - 1) ⟨U.vDot, hv_sub⟩ ∈
            (timoshenkoNeumannOp q).domain := by rfl

/-- Domain submodule $\mathfrak{D}(\mathbb{B}_1)$ inside `TimoshenkoPhaseSpace q`. -/
def timoshenkoDomain (q : TimoshenkoCoefficients) (α : ℝ) :
    Submodule ℂ (TimoshenkoPhaseSpace q) where
  carrier := {U | IsInTimoshenkoDomain q α U}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, by simp, by
      have hz : (⟨(0 : TimoshenkoPhaseSpace q).vDot, Submodule.zero_mem _⟩ :
          (timoshenkoNeumannRpow q (α - 1)).domain) = 0 := Subtype.ext (by simp)
      rw [hz, LinearPMap.map_zero]; simp⟩
  add_mem' {U V} hU hV := by
    rcases hU with ⟨huU, hvU, hsU, hcU, hbU⟩; rcases hV with ⟨huV, hvV, hsV, hcV, hbV⟩
    refine ⟨Submodule.add_mem _ huU huV, Submodule.add_mem _ hvU hvV,
      Submodule.add_mem _ hsU hsV, ?_, ?_⟩
    · convert Submodule.add_mem _ hcU hcV using 1
      simp only [TimoshenkoPhaseSpace.add_u, TimoshenkoPhaseSpace.add_uDot, Submodule.coe_add,
        smul_add]; abel
    · have hmk : (⟨(U + V).vDot, Submodule.add_mem _ hsU hsV⟩ :
          (timoshenkoNeumannRpow q (α - 1)).domain) = ⟨U.vDot, hsU⟩ + ⟨V.vDot, hsV⟩ :=
        Subtype.ext (by simp)
      convert Submodule.add_mem _ hbU hbV using 1
      rw [hmk, LinearPMap.map_add, TimoshenkoPhaseSpace.add_v, Submodule.coe_add]
      simp only [smul_add]; abel
  smul_mem' c {U} hU := by
    rcases hU with ⟨huU, hvU, hsU, hcU, hbU⟩
    refine ⟨Submodule.smul_mem _ c huU, Submodule.smul_mem _ c hvU,
      Submodule.smul_mem _ c hsU, ?_, ?_⟩
    · convert Submodule.smul_mem _ c hcU using 1
      simp only [TimoshenkoPhaseSpace.smul_u, TimoshenkoPhaseSpace.smul_uDot, Submodule.coe_smul,
        smul_add, smul_comm (q.κ₁ : ℂ) c, smul_comm (q.γ₁ : ℂ) c]
    · have hmk : (⟨(c • U).vDot, Submodule.smul_mem _ c hsU⟩ :
          (timoshenkoNeumannRpow q (α - 1)).domain) = c • ⟨U.vDot, hsU⟩ :=
        Subtype.ext (by simp)
      convert Submodule.smul_mem _ c hbU using 1
      rw [hmk, LinearPMap.map_smul, TimoshenkoPhaseSpace.smul_v, Submodule.coe_smul]
      simp only [smul_add, smul_comm (q.b₁ : ℂ) c, smul_comm (q.γ₂ : ℂ) c]

@[simp, grind =]
theorem mem_timoshenkoDomain_iff (q : TimoshenkoCoefficients) (α : ℝ)
    (U : TimoshenkoPhaseSpace q) :
    U ∈ timoshenkoDomain q α ↔ IsInTimoshenkoDomain q α U := by rfl

/-- Membership of $\tilde{u}$ in $\mathrm{dom}(A^{1/2})$ for $\mathfrak{D}(\mathbb{B}_1)$. -/
theorem timoshenkoDomain_uDot_mem {q : TimoshenkoCoefficients} {α : ℝ}
    {U : TimoshenkoPhaseSpace q} (hU : U ∈ timoshenkoDomain q α) :
    U.uDot ∈ (timoshenkoDirichletRpow q (1 / 2)).domain := hU.1

/-- Membership of $\tilde{v}$ in $\mathrm{dom}(A_*^{1/2})$ for elements of
$\mathfrak{D}(\mathbb{B}_1)$. -/
theorem timoshenkoDomain_vDot_mem {q : TimoshenkoCoefficients} {α : ℝ}
    {U : TimoshenkoPhaseSpace q} (hU : U ∈ timoshenkoDomain q α) :
    U.vDot ∈ (timoshenkoNeumannRpow q (1 / 2)).domain := hU.2.1

/-- Membership of $\tilde{v}$ in $\mathrm{dom}(A_*^{\alpha - 1})$ for elements of
$\mathfrak{D}(\mathbb{B}_1)$. -/
theorem timoshenkoDomain_vDot_mem_sub {q : TimoshenkoCoefficients} {α : ℝ}
    {U : TimoshenkoPhaseSpace q} (hU : U ∈ timoshenkoDomain q α) :
    U.vDot ∈ (timoshenkoNeumannRpow q (α - 1)).domain := hU.2.2.choose

/-- Membership of $\kappa_1 u + \gamma_1 \tilde{u}$ in $\mathrm{dom}(A)$ for elements of
$\mathfrak{D}(\mathbb{B}_1)$. -/
theorem timoshenkoDomain_dirichlet_mem {q : TimoshenkoCoefficients} {α : ℝ}
    {U : TimoshenkoPhaseSpace q} (hU : U ∈ timoshenkoDomain q α) :
    (q.κ₁ : ℂ) • (U.u : intervalL2 0 q.l) + (q.γ₁ : ℂ) • U.uDot ∈
      (timoshenkoDirichletOp q).domain := hU.2.2.choose_spec.1

/-- Membership of $b_1 v + \gamma_2 A_*^{\alpha - 1}\tilde{v}$ in $\mathrm{dom}(A_*)$ for elements
of $\mathfrak{D}(\mathbb{B}_1)$. -/
theorem timoshenkoDomain_neumann_mem {q : TimoshenkoCoefficients} {α : ℝ}
    {U : TimoshenkoPhaseSpace q} (hU : U ∈ timoshenkoDomain q α) :
    (q.b₁ : ℂ) • (U.v : intervalZeroMeanL2 0 q.l q.hl) +
      (q.γ₂ : ℂ) • timoshenkoNeumannRpow q (α - 1)
        ⟨U.vDot, timoshenkoDomain_vDot_mem_sub hU⟩ ∈
      (timoshenkoNeumannOp q).domain := hU.2.2.choose_spec.2

private def timoshenkoOpApply (q : TimoshenkoCoefficients) (α : ℝ)
    (U : timoshenkoDomain q α) : TimoshenkoPhaseSpace q :=
  ⟨⟨U.1.uDot, timoshenkoDomain_uDot_mem U.2⟩,
    (q.ρ₁ : ℂ)⁻¹ • (
      -timoshenkoDirichletOp q ⟨_, timoshenkoDomain_dirichlet_mem U.2⟩ -
      (q.κ₁ : ℂ) • timoshenkoNeumannDeriv q U.1.v -
      (q.γ₁ : ℂ) • timoshenkoNeumannDeriv q ⟨U.1.vDot, timoshenkoDomain_vDot_mem U.2⟩),
    ⟨U.1.vDot, timoshenkoDomain_vDot_mem U.2⟩,
    (q.ρ₂ : ℂ)⁻¹ • (
      -timoshenkoNeumannOp q ⟨_, timoshenkoDomain_neumann_mem U.2⟩ +
      (q.κ₁ : ℂ) • timoshenkoShear q U.1 +
      (q.γ₁ : ℂ) • (timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoDomain_uDot_mem U.2⟩ -
        U.1.vDot))⟩

/-- Unbounded evolution generator $\mathbb{B}_1$ of the single Timoshenko beam system on
`TimoshenkoPhaseSpace q`. -/
def timoshenkoOperator (q : TimoshenkoCoefficients) (α : ℝ) :
    TimoshenkoPhaseSpace q →ₗ.[ℂ] TimoshenkoPhaseSpace q where
  domain := timoshenkoDomain q α
  toFun :=
    { toFun := timoshenkoOpApply q α
      map_add' := fun U V ↦ by
        refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_
        · rw [TimoshenkoPhaseSpace.add_u]
          exact Subtype.ext (by
            simp only [timoshenkoOpApply, Submodule.coe_add, TimoshenkoPhaseSpace.add_uDot])
        · rw [TimoshenkoPhaseSpace.add_uDot]; dsimp only [timoshenkoOpApply]
          have h1 : (⟨_, timoshenkoDomain_dirichlet_mem (U + V).2⟩ :
              (timoshenkoDirichletOp q).domain) =
              ⟨_, timoshenkoDomain_dirichlet_mem U.2⟩ +
                ⟨_, timoshenkoDomain_dirichlet_mem V.2⟩ := by
            apply Subtype.ext
            simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_u,
              TimoshenkoPhaseSpace.add_uDot, smul_add]; abel
          have h2 : (⟨(U + V).1.vDot, timoshenkoDomain_vDot_mem (U + V).2⟩ :
              (timoshenkoNeumannRpow q (1 / 2)).domain) =
              ⟨U.1.vDot, timoshenkoDomain_vDot_mem U.2⟩ +
                ⟨V.1.vDot, timoshenkoDomain_vDot_mem V.2⟩ :=
            Subtype.ext (by simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_vDot])
          have h3 : (U + V).1.v = U.1.v + V.1.v := by
            simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_v]
          rw [h1, h2, h3, LinearPMap.map_add, map_add, map_add]; module
        · rw [TimoshenkoPhaseSpace.add_v]
          exact Subtype.ext (by
            simp only [timoshenkoOpApply, Submodule.coe_add, TimoshenkoPhaseSpace.add_vDot])
        · rw [TimoshenkoPhaseSpace.add_vDot]; dsimp only [timoshenkoOpApply]
          have hv_sub : (⟨(U + V).1.vDot, timoshenkoDomain_vDot_mem_sub (U + V).2⟩ :
              (timoshenkoNeumannRpow q (α - 1)).domain) =
              ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ +
                ⟨V.1.vDot, timoshenkoDomain_vDot_mem_sub V.2⟩ :=
            Subtype.ext (by simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_vDot])
          have hrpow : timoshenkoNeumannRpow q (α - 1)
              ⟨(U + V).1.vDot, timoshenkoDomain_vDot_mem_sub (U + V).2⟩ =
              timoshenkoNeumannRpow q (α - 1) ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ +
                timoshenkoNeumannRpow q (α - 1)
                  ⟨V.1.vDot, timoshenkoDomain_vDot_mem_sub V.2⟩ := by
            rw [hv_sub, (timoshenkoNeumannRpow q (α - 1)).map_add]
          have h1 : (⟨_, timoshenkoDomain_neumann_mem (U + V).2⟩ :
              (timoshenkoNeumannOp q).domain) =
              ⟨_, timoshenkoDomain_neumann_mem U.2⟩ +
                ⟨_, timoshenkoDomain_neumann_mem V.2⟩ := by
            apply Subtype.ext; dsimp only; rw [hrpow]
            simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_v, smul_add]; abel
          have h2 : (⟨(U + V).1.uDot, timoshenkoDomain_uDot_mem (U + V).2⟩ :
              (timoshenkoDirichletRpow q (1 / 2)).domain) =
              ⟨U.1.uDot, timoshenkoDomain_uDot_mem U.2⟩ +
                ⟨V.1.uDot, timoshenkoDomain_uDot_mem V.2⟩ :=
            Subtype.ext (by simp only [Submodule.coe_add, TimoshenkoPhaseSpace.add_uDot])
          have h3 : (U + V).1 = U.1 + V.1 := Submodule.coe_add U V
          rw [h1, h2, h3, TimoshenkoPhaseSpace.add_vDot, LinearPMap.map_add,
            (timoshenkoShear q).map_add, (timoshenkoDirichletDeriv q).map_add]; module
      map_smul' := fun c U ↦ by
        refine TimoshenkoPhaseSpace.ext ?_ ?_ ?_ ?_
        · rw [TimoshenkoPhaseSpace.smul_u]
          exact Subtype.ext (by
            simp only [timoshenkoOpApply, RingHom.id_apply, SetLike.val_smul,
              TimoshenkoPhaseSpace.smul_uDot])
        · rw [TimoshenkoPhaseSpace.smul_uDot]; dsimp only [timoshenkoOpApply, RingHom.id_apply]
          have h1 : (⟨_, timoshenkoDomain_dirichlet_mem (c • U).2⟩ :
              (timoshenkoDirichletOp q).domain) =
              c • ⟨_, timoshenkoDomain_dirichlet_mem U.2⟩ := by
            apply Subtype.ext
            simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_u,
              TimoshenkoPhaseSpace.smul_uDot, smul_add, smul_comm (q.κ₁ : ℂ) c,
              smul_comm (q.γ₁ : ℂ) c]
          have h2 : (⟨(c • U).1.vDot, timoshenkoDomain_vDot_mem (c • U).2⟩ :
              (timoshenkoNeumannRpow q (1 / 2)).domain) =
              c • ⟨U.1.vDot, timoshenkoDomain_vDot_mem U.2⟩ :=
            Subtype.ext (by simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_vDot])
          have h3 : (c • U).1.v = c • U.1.v := by
            simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_v]
          rw [h1, h2, h3, LinearPMap.map_smul, map_smul, map_smul]; module
        · rw [TimoshenkoPhaseSpace.smul_v]
          exact Subtype.ext (by
            simp only [timoshenkoOpApply, RingHom.id_apply, SetLike.val_smul,
              TimoshenkoPhaseSpace.smul_vDot])
        · rw [TimoshenkoPhaseSpace.smul_vDot]; dsimp only [timoshenkoOpApply, RingHom.id_apply]
          have hv_sub : (⟨(c • U).1.vDot, timoshenkoDomain_vDot_mem_sub (c • U).2⟩ :
              (timoshenkoNeumannRpow q (α - 1)).domain) =
              c • ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ :=
            Subtype.ext (by simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_vDot])
          have hrpow : timoshenkoNeumannRpow q (α - 1)
              ⟨(c • U).1.vDot, timoshenkoDomain_vDot_mem_sub (c • U).2⟩ =
              c • timoshenkoNeumannRpow q (α - 1)
                ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ := by
            rw [hv_sub, (timoshenkoNeumannRpow q (α - 1)).map_smul]
          have h1 : (⟨_, timoshenkoDomain_neumann_mem (c • U).2⟩ :
              (timoshenkoNeumannOp q).domain) =
              c • ⟨_, timoshenkoDomain_neumann_mem U.2⟩ := by
            apply Subtype.ext; dsimp only; rw [hrpow]
            simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_v, smul_add,
              smul_comm (q.b₁ : ℂ) c, smul_comm (q.γ₂ : ℂ) c]
          have h2 : (⟨(c • U).1.uDot, timoshenkoDomain_uDot_mem (c • U).2⟩ :
              (timoshenkoDirichletRpow q (1 / 2)).domain) =
              c • ⟨U.1.uDot, timoshenkoDomain_uDot_mem U.2⟩ :=
            Subtype.ext (by simp only [SetLike.val_smul, TimoshenkoPhaseSpace.smul_uDot])
          have h3 : (c • U).1 = c • U.1 := by simp only [SetLike.val_smul]
          rw [h1, h2, h3, TimoshenkoPhaseSpace.smul_vDot, LinearPMap.map_smul,
            (timoshenkoShear q).map_smul, (timoshenkoDirichletDeriv q).map_smul]; module }

@[simp, grind =]
theorem timoshenkoOperator_domain (q : TimoshenkoCoefficients) (α : ℝ) :
    (timoshenkoOperator q α).domain = timoshenkoDomain q α := by rfl

/-- Domain membership of $\tilde{u}$ in $\mathrm{dom}(A^{1/2})$ for `timoshenkoOperator`. -/
theorem timoshenkoOperator_u_mem {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    U.1.uDot ∈ (timoshenkoDirichletRpow q (1 / 2)).domain := timoshenkoDomain_uDot_mem U.2

/-- Domain membership of $\tilde{v}$ in $\mathrm{dom}(A_*^{1/2})$ for `timoshenkoOperator`. -/
theorem timoshenkoOperator_v_mem {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    U.1.vDot ∈ (timoshenkoNeumannRpow q (1 / 2)).domain := timoshenkoDomain_vDot_mem U.2

/-- Domain membership of $\tilde{v}$ in $\mathrm{dom}(A_*^{\alpha - 1})$ for
`timoshenkoOperator`. -/
theorem timoshenkoOperator_vDot_mem_sub {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    U.1.vDot ∈ (timoshenkoNeumannRpow q (α - 1)).domain := timoshenkoDomain_vDot_mem_sub U.2

/-- Domain membership of $\kappa_1 u + \gamma_1 \tilde{u}$ in $\mathrm{dom}(A)$ for
`timoshenkoOperator`. -/
theorem timoshenkoOperator_dirichlet_mem {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    (q.κ₁ : ℂ) • (U.1.u : intervalL2 0 q.l) + (q.γ₁ : ℂ) • U.1.uDot ∈
      (timoshenkoDirichletOp q).domain := timoshenkoDomain_dirichlet_mem U.2

/-- Domain membership of $b_1 v + \gamma_2 A_*^{\alpha - 1} \tilde{v}$ in $\mathrm{dom}(A_*)$
for `timoshenkoOperator`. -/
theorem timoshenkoOperator_neumann_mem {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    (q.b₁ : ℂ) • (U.1.v : intervalZeroMeanL2 0 q.l q.hl) +
      (q.γ₂ : ℂ) • timoshenkoNeumannRpow q (α - 1)
        ⟨U.1.vDot, timoshenkoOperator_vDot_mem_sub U⟩ ∈
      (timoshenkoNeumannOp q).domain := timoshenkoDomain_neumann_mem U.2

@[simp, grind =]
theorem timoshenkoOperator_u (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    (timoshenkoOperator q α U).u = ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ := by rfl

@[simp, grind =]
theorem timoshenkoOperator_v (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    (timoshenkoOperator q α U).v = ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩ := by rfl

@[simp, grind =]
theorem timoshenkoOperator_uDot (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    (timoshenkoOperator q α U).uDot =
      (q.ρ₁ : ℂ)⁻¹ • (
        -timoshenkoDirichletOp q ⟨_, timoshenkoOperator_dirichlet_mem U⟩ -
        (q.κ₁ : ℂ) • timoshenkoNeumannDeriv q U.1.v -
        (q.γ₁ : ℂ) • timoshenkoNeumannDeriv q ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩) := by rfl

@[simp, grind =]
theorem timoshenkoOperator_vDot (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    (timoshenkoOperator q α U).vDot =
      (q.ρ₂ : ℂ)⁻¹ • (
        -timoshenkoNeumannOp q ⟨_, timoshenkoOperator_neumann_mem U⟩ +
        (q.κ₁ : ℂ) • timoshenkoShear q U.1 +
        (q.γ₁ : ℂ) • (timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ -
          U.1.vDot)) := by rfl

/-! ### 2. Weak Inner-Product Identities, Domain Density, and Dissipativity -/

private lemma timoshenkoDomain_rpow_sub_mem_half {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    timoshenkoNeumannRpow q (α - 1) ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ ∈
      (timoshenkoNeumannRpow q (1 / 2)).domain ∧
    U.1.vDot ∈ (timoshenkoNeumannRpow q (1 / 2 + (α - 1))).domain := by
  have hw_half := neumann_dom_mono q (by norm_num : (1 / 2 : ℝ) ≤ 1)
    ((timoshenko_mem_neumannOp_iff_rpow_one q _).mp (timoshenkoDomain_neumann_mem U.2))
  have hdiff : (q.γ₂ : ℂ) • timoshenkoNeumannRpow q (α - 1)
      ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ ∈
      (timoshenkoNeumannRpow q (1 / 2)).domain := by
    convert Submodule.sub_mem _ hw_half (Submodule.smul_mem _ (q.b₁ : ℂ) U.1.v.2) using 1; abel
  have hrpow_mem : timoshenkoNeumannRpow q (α - 1)
      ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ ∈
      (timoshenkoNeumannRpow q (1 / 2)).domain := by
    have h := Submodule.smul_mem (timoshenkoNeumannRpow q (1 / 2)).domain (q.γ₂ : ℂ)⁻¹ hdiff
    rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr q.hγ₂.ne')] at h
  exact ⟨hrpow_mem, (LinearPMap.rpow_rpow_mem_domain_iff_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) (timoshenko_gap_pos q)
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) (1 / 2) (α - 1) _).mp hrpow_mem⟩

/-- Membership of $\tilde{v}$ in $\mathrm{dom}(A_*^{\alpha / 2})$ for elements of
$\mathfrak{D}(\mathbb{B}_1)$. -/
theorem timoshenkoOperator_vDot_mem_half_alpha {q : TimoshenkoCoefficients} {α : ℝ}
    (U : (timoshenkoOperator q α).domain) :
    U.1.vDot ∈ (timoshenkoNeumannRpow q (α / 2)).domain := by
  by_cases hα1 : α ≤ 1
  · exact neumann_dom_mono q (by linarith : α / 2 ≤ 1 / 2) (timoshenkoOperator_v_mem U)
  · exact neumann_dom_mono q (by linarith : α / 2 ≤ 1 / 2 + (α - 1))
      (timoshenkoDomain_rpow_sub_mem_half U).2

/-- Integration-by-parts identity $\langle \varphi, v_x \rangle = -\langle \varphi_x, v \rangle$
for $\varphi \in \mathrm{dom}(A^{1/2})$ and $v \in \mathrm{dom}(A_*^{1/2})$. -/
theorem inner_phi_neumannDeriv (q : TimoshenkoCoefficients)
    (φ : (timoshenkoDirichletRpow q (1 / 2)).domain)
    (v : (timoshenkoNeumannRpow q (1 / 2)).domain) :
    ⟪(φ : intervalL2 0 q.l), timoshenkoNeumannDeriv q v⟫_ℂ =
      -⟪timoshenkoDirichletDeriv q φ, (v : intervalZeroMeanL2 0 q.l q.hl)⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ)
    (inner_dirichletDeriv1D_eq_neg_inner_neumannZeroMeanDeriv1D 0 q.l q.hl φ v)
  rw [map_neg, inner_conj_symm, inner_conj_symm] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma inner_dirichletOp_eq_inner_deriv (q : TimoshenkoCoefficients)
    (w : (timoshenkoDirichletOp q).domain) (φ : (timoshenkoDirichletRpow q (1 / 2)).domain) :
    ∃ hw_half : (w : intervalL2 0 q.l) ∈ (timoshenkoDirichletRpow q (1 / 2)).domain,
      ⟪(φ : intervalL2 0 q.l), timoshenkoDirichletOp q w⟫_ℂ =
        ⟪timoshenkoDirichletDeriv q φ,
          timoshenkoDirichletDeriv q ⟨(w : intervalL2 0 q.l), hw_half⟩⟫_ℂ := by
  obtain ⟨hw_half, hdw, hAw⟩ := dirichletLaplacian1D_eq_neg_neumannZeroMeanDeriv1D 0 q.l q.hl w
  exact ⟨hw_half, by rw [hAw, inner_neg_right, inner_phi_neumannDeriv q φ ⟨_, hdw⟩, neg_neg]⟩

private lemma inner_neumannOp_eq_inner_rpow_half (q : TimoshenkoCoefficients)
    (w : (timoshenkoNeumannOp q).domain) (ψ : (timoshenkoNeumannRpow q (1 / 2)).domain) :
    ∃ hw_half : (w : intervalZeroMeanL2 0 q.l q.hl) ∈ (timoshenkoNeumannRpow q (1 / 2)).domain,
      ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl), timoshenkoNeumannOp q w⟫_ℂ =
        ⟪timoshenkoNeumannRpow q (1 / 2) ψ,
          timoshenkoNeumannRpow q (1 / 2) ⟨(w : intervalZeroMeanL2 0 q.l q.hl), hw_half⟩⟫_ℂ := by
  have hw1 := (timoshenko_mem_neumannOp_iff_rpow_one q _).mp w.2
  refine ⟨neumann_dom_mono q (by norm_num : (1 / 2 : ℝ) ≤ 1) hw1, ?_⟩
  have h1 : timoshenkoNeumannOp q w = timoshenkoNeumannRpow q 1 ⟨_, hw1⟩ :=
    ((LinearPMap.ext_iff.mp (LinearPMap.rpow_one
      (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
      (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl))).2 (hf := hw1) (hg := w.2)).symm
  rw [h1, ← inner_conj_symm, LinearPMap.inner_rpow_eq_inner_rpow_half_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) (timoshenko_gap_pos q)
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) 1 ⟨_, hw1⟩ ψ, inner_conj_symm]

/-- Weak identity for the second component $\rho_1 \langle \varphi, (\mathbb{B}_1 U)_{\tilde{u}}
\rangle$ tested against $\varphi \in \mathrm{dom}(A^{1/2})$. -/
theorem inner_timoshenkoOperator_uDot (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) (φ : (timoshenkoDirichletRpow q (1 / 2)).domain) :
    (q.ρ₁ : ℂ) * ⟪(φ : intervalL2 0 q.l), (timoshenkoOperator q α U).uDot⟫_ℂ =
      -(q.κ₁ : ℂ) * ⟪timoshenkoDirichletDeriv q φ, timoshenkoShear q U.1⟫_ℂ -
      (q.γ₁ : ℂ) * ⟪timoshenkoDirichletDeriv q φ,
        timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot⟫_ℂ := by
  rw [timoshenkoOperator_uDot, inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr q.hρ₁.ne'), one_mul]
  obtain ⟨hw_half, hAw⟩ :=
    inner_dirichletOp_eq_inner_deriv q ⟨_, timoshenkoDomain_dirichlet_mem U.2⟩ φ
  have hmk : (⟨_, hw_half⟩ : (timoshenkoDirichletRpow q (1 / 2)).domain) =
      (q.κ₁ : ℂ) • U.1.u + (q.γ₁ : ℂ) • ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ := rfl
  simp only [inner_sub_right, inner_neg_right, inner_smul_right, hAw, hmk, map_add, map_smul,
    inner_add_right, inner_phi_neumannDeriv, timoshenkoShear_apply]; ring

/-- Weak identity for the fourth component $\rho_2 \langle \psi, (\mathbb{B}_1 U)_{\tilde{v}}
\rangle$ tested against $\psi \in \mathrm{dom}(A_*^{1/2}) \cap \mathrm{dom}(A_*^{\alpha/2})$. -/
theorem inner_timoshenkoOperator_vDot (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) (ψ : (timoshenkoNeumannRpow q (1 / 2)).domain)
    (hψ : (ψ : intervalZeroMeanL2 0 q.l q.hl) ∈ (timoshenkoNeumannRpow q (α / 2)).domain) :
    (q.ρ₂ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl), (timoshenkoOperator q α U).vDot⟫_ℂ =
      -(q.b₁ : ℂ) * ⟪timoshenkoNeumannRpow q (1 / 2) ψ, timoshenkoNeumannRpow q (1 / 2) U.1.v⟫_ℂ -
      (q.γ₂ : ℂ) * ⟪timoshenkoNeumannRpow q (α / 2) ⟨(ψ : _), hψ⟩,
        timoshenkoNeumannRpow q (α / 2)
          ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩⟫_ℂ +
      (q.κ₁ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl), timoshenkoShear q U.1⟫_ℂ +
      (q.γ₁ : ℂ) * ⟪(ψ : intervalZeroMeanL2 0 q.l q.hl),
        timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot⟫_ℂ := by
  rw [timoshenkoOperator_vDot, inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr q.hρ₂.ne'), one_mul]
  obtain ⟨hw_half, hAw⟩ :=
    inner_neumannOp_eq_inner_rpow_half q ⟨_, timoshenkoDomain_neumann_mem U.2⟩ ψ
  obtain ⟨hrpow_mem, hv_add⟩ := timoshenkoDomain_rpow_sub_mem_half U
  have hmk : (⟨_, hw_half⟩ : (timoshenkoNeumannRpow q (1 / 2)).domain) = (q.b₁ : ℂ) • U.1.v +
      (q.γ₂ : ℂ) • ⟨timoshenkoNeumannRpow q (α - 1)
        ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩, hrpow_mem⟩ := rfl
  have hcomp := LinearPMap.rpow_rpow_apply_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) (timoshenko_gap_pos q)
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) (1 / 2) (α - 1)
    ⟨U.1.vDot, timoshenkoDomain_vDot_mem_sub U.2⟩ hv_add
  have hsplit := LinearPMap.inner_rpow_rpow_eq_of_add_eq_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) (timoshenko_gap_pos q)
    (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl)
    (p := 1 / 2) (q := 1 / 2 + (α - 1)) (r := α / 2) (s := α / 2) (by ring)
    ψ hψ ⟨U.1.vDot, hv_add⟩ (timoshenkoOperator_vDot_mem_half_alpha U)
  simp only [inner_add_right, inner_neg_right, inner_smul_right, hAw, hmk, LinearPMap.map_add,
    LinearPMap.map_smul, hcomp, hsplit]; ring

/-- The domain $\mathfrak{D}(\mathbb{B}_1)$ is dense in `TimoshenkoPhaseSpace q` for every
$\alpha \in \mathbb{R}$. -/
theorem dense_timoshenkoOperator_domain (q : TimoshenkoCoefficients) (α : ℝ) :
    Dense ((timoshenkoOperator q α).domain : Set (TimoshenkoPhaseSpace q)) := by
  rw [Metric.dense_iff]; intro U ε hε
  let approx (N : ℕ) : TimoshenkoPhaseSpace q :=
    ⟨⟨fourierTrunc (intervalSineBasis 0 q.l q.hl) (U.u : intervalL2 0 q.l) N,
        sineFourierTrunc_mem_rpow_domain 0 q.l q.hl (1 / 2) (U.u : intervalL2 0 q.l) N⟩,
      fourierTrunc (intervalSineBasis 0 q.l q.hl) U.uDot N,
      ⟨fourierTrunc (intervalCosineZeroMeanBasis 0 q.l q.hl)
          (U.v : intervalZeroMeanL2 0 q.l q.hl) N,
        cosineFourierTrunc_mem_rpow_domain 0 q.l q.hl (1 / 2) (U.v : _) N⟩,
      fourierTrunc (intervalCosineZeroMeanBasis 0 q.l q.hl) U.vDot N⟩
  have hmem (N : ℕ) : approx N ∈ (timoshenkoOperator q α).domain := by
    have hvDot_sub := cosineFourierTrunc_mem_rpow_domain 0 q.l q.hl (α - 1) U.vDot N
    have hrpow1 := (timoshenko_mem_neumannOp_iff_rpow_one q _).mpr <|
      LinearPMap.rpow_rpow_mem_domain_of_spectralGap
        (isSelfAdjoint_neumannZeroMeanLaplacian1D 0 q.l q.hl)
        (isNonnegative_neumannZeroMeanLaplacian1D 0 q.l q.hl) (timoshenko_gap_pos q)
        (spectralGap_neumannZeroMeanLaplacian1D 0 q.l q.hl) 1 (α - 1) ⟨(approx N).vDot, hvDot_sub⟩
        (cosineFourierTrunc_mem_rpow_domain 0 q.l q.hl (1 + (α - 1)) U.vDot N)
    exact ⟨sineFourierTrunc_mem_rpow_domain 0 q.l q.hl (1 / 2) U.uDot N,
      cosineFourierTrunc_mem_rpow_domain 0 q.l q.hl (1 / 2) U.vDot N, hvDot_sub,
      Submodule.add_mem _
        (Submodule.smul_mem _ _ ((timoshenko_mem_dirichletOp_iff_rpow_one q _).mpr
          (sineFourierTrunc_mem_rpow_domain 0 q.l q.hl 1 (U.u : _) N)))
        (Submodule.smul_mem _ _ ((timoshenko_mem_dirichletOp_iff_rpow_one q _).mpr
          (sineFourierTrunc_mem_rpow_domain 0 q.l q.hl 1 U.uDot N))),
      Submodule.add_mem _
        (Submodule.smul_mem _ _ ((timoshenko_mem_neumannOp_iff_rpow_one q _).mpr
          (cosineFourierTrunc_mem_rpow_domain 0 q.l q.hl 1 (U.v : _) N)))
        (Submodule.smul_mem _ _ hrpow1)⟩
  have hs1 : Tendsto (fun N ↦ (approx N).uDot) atTop (𝓝 U.uDot) := by
    simp_rw [approx, fourierTrunc_def]
    exact ((intervalSineBasis 0 q.l q.hl).hasSum_repr U.uDot).tendsto_sum_nat
  have hs2 : Tendsto (fun N ↦ (approx N).vDot) atTop (𝓝 U.vDot) := by
    simp_rw [approx, fourierTrunc_def]
    exact ((intervalCosineZeroMeanBasis 0 q.l q.hl).hasSum_repr U.vDot).tendsto_sum_nat
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hs1).pow 2
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hs2).pow 2
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_sineFourierTrunc_rpow_half 0 q.l q.hl U.u).2).pow 2
  have h4 := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_cosineFourierTrunc_rpow_half 0 q.l q.hl U.v).2).pow 2
  have hbound : Tendsto (fun N ↦ q.ρ₁ * ‖(approx N).uDot - U.uDot‖ ^ 2 +
      q.ρ₂ * ‖(approx N).vDot - U.vDot‖ ^ 2 +
      2 * q.κ₁ * ‖timoshenkoDirichletRpow q (1 / 2) (approx N).u -
        timoshenkoDirichletRpow q (1 / 2) U.u‖ ^ 2 +
      (q.b₁ + 2 * q.κ₁ * (q.l / Real.pi) ^ 2) *
        ‖timoshenkoNeumannRpow q (1 / 2) (approx N).v -
          timoshenkoNeumannRpow q (1 / 2) U.v‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)
  have hsq : Tendsto (fun N ↦ ‖approx N - U‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ sq_nonneg _)
      fun N ↦ by
        have hc := timoshenko_norm_sq_le_components (approx N - U)
        rw [TimoshenkoPhaseSpace.sub_uDot, TimoshenkoPhaseSpace.sub_vDot,
          TimoshenkoPhaseSpace.sub_u, TimoshenkoPhaseSpace.sub_v, norm_dirichletDeriv1D,
          norm_neumannZeroMeanDeriv1D, LinearPMap.map_sub, LinearPMap.map_sub] at hc
        exact hc
  have htend : Tendsto approx atTop (𝓝 U) := tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  obtain ⟨N, hN⟩ := (tendsto_iff_dist_tendsto_zero.mp htend).eventually (gt_mem_nhds hε) |>.exists
  exact ⟨approx N, hN, hmem N⟩

/-- Exact energy dissipation identity on $\mathfrak{D}(\mathbb{B}_1)$:
$\mathrm{Re}\,\langle \mathbb{B}_1 U, U \rangle_{\mathcal{H}_1} =
-\gamma_1 \|\tilde{u}_x - \tilde{v}\|^2 - \gamma_2 \|A_*^{\alpha/2} \tilde{v}\|^2$. -/
theorem re_inner_timoshenkoOperator_eq (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    (⟪timoshenkoOperator q α U, (U : TimoshenkoPhaseSpace q)⟫_ℂ).re =
      -q.γ₁ * ‖timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot‖ ^ 2 -
      q.γ₂ * ‖timoshenkoNeumannRpow q (α / 2)
        ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩‖ ^ 2 := by
  rw [re_inner_conj_c (U : TimoshenkoPhaseSpace q) (timoshenkoOperator q α U), timoshenko_inner_eq,
    inner_timoshenkoOperator_uDot q α U ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩,
    inner_timoshenkoOperator_vDot q α U ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩
      (timoshenkoOperator_vDot_mem_half_alpha U),
    timoshenkoShear_apply q (timoshenkoOperator q α U), timoshenkoOperator_u, timoshenkoOperator_v]
  set dsh := timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot
  have hr1 : (⟪timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩,
      timoshenkoShear q U.1⟫_ℂ).re - (⟪U.1.vDot, timoshenkoShear q U.1⟫_ℂ).re =
      (⟪timoshenkoShear q U.1, dsh⟫_ℂ).re := by
    rw [← Complex.sub_re, ← inner_sub_left, re_inner_conj_c (timoshenkoShear q U.1) dsh]
  have hr2 : (⟪timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩, dsh⟫_ℂ).re -
      (⟪U.1.vDot, dsh⟫_ℂ).re = ‖dsh‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_left]; exact re_inner_self_c dsh
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_inner_self_c]
  rw [re_inner_conj_c (timoshenkoNeumannRpow q (1 / 2) U.1.v)
    (timoshenkoNeumannRpow q (1 / 2) ⟨U.1.vDot, timoshenkoOperator_v_mem U⟩)]
  linear_combination -q.κ₁ * hr1 - q.γ₁ * hr2

/-- Dissipativity of $\mathbb{B}_1$: $\mathrm{Re}\,\langle \mathbb{B}_1 U, U \rangle_{\mathcal{H}_1}
\le 0$ for all $U \in \mathfrak{D}(\mathbb{B}_1)$. -/
theorem re_inner_timoshenkoOperator_nonpos (q : TimoshenkoCoefficients) (α : ℝ)
    (U : (timoshenkoOperator q α).domain) :
    (⟪timoshenkoOperator q α U, (U : TimoshenkoPhaseSpace q)⟫_ℂ).re ≤ 0 := by
  rw [re_inner_timoshenkoOperator_eq]
  linarith [mul_nonneg q.hγ₁.le (sq_nonneg
      ‖timoshenkoDirichletDeriv q ⟨U.1.uDot, timoshenkoOperator_u_mem U⟩ - U.1.vDot‖),
    mul_nonneg q.hγ₂.le (sq_nonneg
      ‖timoshenkoNeumannRpow q (α / 2) ⟨U.1.vDot, timoshenkoOperator_vDot_mem_half_alpha U⟩‖)]

end Papers.arxiv_2510_09865

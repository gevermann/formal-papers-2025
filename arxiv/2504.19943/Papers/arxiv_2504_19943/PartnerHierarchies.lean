module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19943.NonphysicalPartnerSpectra
public import Papers.arxiv_2504_19943.PhysicalPartners

/-!
# SUSY Partner Diagram, Iterated Jaynes-Cummings Hierarchies, and Three-Partner Spectral Ordering

Formalizes Section 5.3 ("Summary of JC Hamiltonians SUSY partners"), Figure 4,
Equations (5.35)–(5.38), and the Figure 3 three-Hamiltonian spectral ordering of
`arXiv:2504.19943v2` under standard Lean axioms:

* **Partner diagram**: the unitary-transformed anti-JC intertwiner `S ∘ L` (`S = σ_y`,
  `L = diag(-a⁺, a⁻)`), vertical intertwining `H_JC(δ) → H_JC(-δ)` and between positive/negative
  partner pairs, detuning sign invariance of `\widetilde H_aJC^{(±1)}`, and the complete 9-arrow
  commutative intertwining diagram on `SpinorSchwartz` and `SpinorSmooth Ω`.
* **Iterated hierarchies**: the four families `H_JC^{(n)}`, `H_JC^{(-n)}`, `H_aJC^{(n)}`, and
  `H_aJC^{(-n)}`, unitary `σ_y`-equivalence with shifted `H_aJC`, one-step and recursively
  composed `n`-step intertwining operators, exact physical spectra (`2n` gained vs. `2n` lost
  levels), and resonant endpoints at `δ² = k λ²`.
* **Three-partner spectral ordering**: sharp monotonicity criteria and the benchmark ordering
  `\widetilde\varepsilon_n^{(-1)} > \varepsilon_n^{(0)} > \widetilde\varepsilon_n^{(1)}` at
  `(δ = 3, λ = 5 / 4)` for both JC and anti-JC partner triples.

## Main declarations

* Partner diagram: `ajcEquivIntertwinerSchwartz`, `ajcEquivIntertwinerSmooth`,
  `ajcEquivAdjointIntertwinerSchwartz`, `ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp`,
  `fig7_partner_diagram_schwartz`, `fig7_partner_diagram_smooth`.
* Iterated hierarchies: `jcHierarchyPosSchwartzOp`, `jcHierarchyNegSchwartzOp`,
  `ajcHierarchyPosSchwartzOp`, `ajcHierarchyNegSchwartzOp` (and `Smooth` counterparts),
  `jcHierarchyPosIntertwinerSchwartz`, `jcHierarchyNegIntertwinerSchwartz`,
  `ajcHierarchyPosIntertwinerSchwartz`, `ajcHierarchyNegIntertwinerSchwartz`,
  `jcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp`,
  `jcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp`,
  `ajcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp_neg`,
  `ajcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp_neg`.
* Hierarchy spectra & resonant endpoints: `jcHierarchyPosGroundEnergy`, `jcHierarchyPosEnergy`,
  `jcHierarchyNegGroundEnergy`, `jcHierarchyNegEnergy`, `ajcHierarchyPosGroundEnergy`,
  `ajcHierarchyNegGroundEnergy`, `jcHierarchyPosSchwartzOp_resonant_endpoint`,
  `jcHierarchyNegSchwartzOp_zero_detuning`.
* Three-partner ordering: `three_partner_energy_strict_mono_true`,
  `three_partner_energy_strict_mono_false_iff`, `three_partner_energy_strict_mono`,
  `three_ground_energy_strict_mono`, `fig3_three_partner_spectral_ordering`.

## Source correspondence

* Figure 3 (`25_JC_13august_arxiv_V2.tex`, lines 900–904):
  `three_partner_energy_strict_mono_true`, `three_partner_energy_strict_mono_false_iff`,
  `three_partner_energy_strict_mono`, `three_ground_energy_strict_mono`,
  `fig3_three_partner_spectral_ordering`.
* Section 5.3 (`25_JC_13august_arxiv_V2.tex`, lines 1225–1323):
  * Figure 4 (`\label{fig7}`, lines 1248–1293): `ajcEquivIntertwinerSchwartz`,
    `ajcEquivIntertwinerSmooth`, `fig7_partner_diagram_schwartz`, `fig7_partner_diagram_smooth`.
  * Eqs (5.35)–(5.36) (lines 1300–1309): `jcHierarchyPosSchwartzOp`, `jcHierarchyNegSchwartzOp`,
    `jcHierarchyPos_step_intertwine_schwartz`, `jcHierarchyNeg_step_intertwine_schwartz`,
    `jcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp`,
    `jcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp`.
  * Eqs (5.37)–(5.38) (lines 1310–1322): `ajcHierarchyPosSchwartzOp`, `ajcHierarchyNegSchwartzOp`,
    `sigmaY_conj_ajcSchwartzOp_sub_nat`, `sigmaY_conj_ajcSchwartzOp_add_nat`,
    `ajcHierarchyPos_step_intertwine_schwartz`, `ajcHierarchyNeg_step_intertwine_schwartz`,
    `ajcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp_neg`,
    `ajcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp_neg`.

## Formalization Notes

None.
-/

public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Six-Hamiltonian Partner Diagram and `S ∘ L` Vertical Intertwiner -/

section PartnerDiagram

private lemma sigmaYOp_comp_self {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℂ V] [ContinuousConstSMul ℂ V] :
    (matOpCLM (liftConstMatOp (V := V) sigmaY)).comp
      (matOpCLM (liftConstMatOp (V := V) sigmaY)) = ContinuousLinearMap.id ℂ (Fin 2 → V) := by
  rw [matOpCLM_mul, ← liftConstMatOp_mul, sigmaY_sq, liftConstMatOp_one, matOpCLM_one]

private lemma intertwine_sub_smul_id {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E]
    {A H H' : E →L[ℂ] E} (h : A.comp H = H'.comp A) (c : ℂ) :
    A.comp (H - c • ContinuousLinearMap.id ℂ E) =
      (H' - c • ContinuousLinearMap.id ℂ E).comp A := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, h,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

private lemma intertwine_add_smul_id {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E]
    {A H H' : E →L[ℂ] E} (h : A.comp H = H'.comp A) (c : ℂ) :
    A.comp (H + c • ContinuousLinearMap.id ℂ E) =
      (H' + c • ContinuousLinearMap.id ℂ E).comp A := by
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, h,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

private lemma intertwine_sub_id {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E]
    {A H H' : E →L[ℂ] E} (h : A.comp H = H'.comp A) :
    A.comp (H - ContinuousLinearMap.id ℂ E) = (H' - ContinuousLinearMap.id ℂ E).comp A := by
  simpa only [one_smul] using intertwine_sub_smul_id h 1

private lemma intertwine_add_id {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E]
    {A H H' : E →L[ℂ] E} (h : A.comp H = H'.comp A) :
    A.comp (H + ContinuousLinearMap.id ℂ E) = (H' + ContinuousLinearMap.id ℂ E).comp A := by
  simpa only [one_smul] using intertwine_add_smul_id h 1

/-- Unitary-transformed anti-JC intertwining operator `S ∘ L` (`S = σ_y`, `L = diag(-a⁺, a⁻)`)
acting on `SpinorSchwartz`. -/
def ajcEquivIntertwinerSchwartz : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  (matOpCLM (liftConstMatOp sigmaY)).comp ajcIntertwinerSchwartz
theorem ajcEquivIntertwinerSchwartz_def : ajcEquivIntertwinerSchwartz =
    (matOpCLM (liftConstMatOp sigmaY)).comp ajcIntertwinerSchwartz := by rfl
@[simp, grind =] theorem ajcEquivIntertwinerSchwartz_apply_zero (u : SpinorSchwartz) :
    ajcEquivIntertwinerSchwartz u 0 = -(Complex.I • annihSchwartzCLM (u 1)) := by
  rw [ajcEquivIntertwinerSchwartz_def, ContinuousLinearMap.comp_apply, matOpCLM_apply,
    Fin.sum_univ_two, liftConstMatOp_apply, liftConstMatOp_apply, sigmaY_def]; simp
@[simp, grind =] theorem ajcEquivIntertwinerSchwartz_apply_one (u : SpinorSchwartz) :
    ajcEquivIntertwinerSchwartz u 1 = -(Complex.I • creatSchwartzCLM (u 0)) := by
  rw [ajcEquivIntertwinerSchwartz_def, ContinuousLinearMap.comp_apply, matOpCLM_apply,
    Fin.sum_univ_two, liftConstMatOp_apply, liftConstMatOp_apply, sigmaY_def]; simp

/-- Unitary-transformed anti-JC intertwining operator `S ∘ L` (`S = σ_y`, `L = diag(-a⁺, a⁻)`)
acting on `SpinorSmooth Ω`. -/
def ajcEquivIntertwinerSmooth (Ω : Opens ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  (matOpCLM (liftConstMatOp sigmaY)).comp (ajcIntertwinerSmooth Ω)
theorem ajcEquivIntertwinerSmooth_def (Ω : Opens ℝ) : ajcEquivIntertwinerSmooth Ω =
    (matOpCLM (liftConstMatOp sigmaY)).comp (ajcIntertwinerSmooth Ω) := by rfl
@[simp, grind =] theorem ajcEquivIntertwinerSmooth_apply_zero (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    ajcEquivIntertwinerSmooth Ω u 0 = -(Complex.I • annihSmoothCLM Ω (u 1)) := by
  rw [ajcEquivIntertwinerSmooth_def, ContinuousLinearMap.comp_apply, matOpCLM_apply,
    Fin.sum_univ_two, liftConstMatOp_apply, liftConstMatOp_apply, sigmaY_def]; simp
@[simp, grind =] theorem ajcEquivIntertwinerSmooth_apply_one (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    ajcEquivIntertwinerSmooth Ω u 1 = -(Complex.I • creatSmoothCLM Ω (u 0)) := by
  rw [ajcEquivIntertwinerSmooth_def, ContinuousLinearMap.comp_apply, matOpCLM_apply,
    Fin.sum_univ_two, liftConstMatOp_apply, liftConstMatOp_apply, sigmaY_def]; simp
@[simp] theorem toSpinorSmoothTopCLM_ajcEquivIntertwinerSchwartz (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (ajcEquivIntertwinerSchwartz u) =
      ajcEquivIntertwinerSmooth ⊤ (toSpinorSmoothTopCLM u) :=
  funext fun i ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [map_neg, map_smul]

/-- Formal `L²` adjoint `L⁺ ∘ S` of `ajcEquivIntertwinerSchwartz` on `SpinorSchwartz`. -/
def ajcEquivAdjointIntertwinerSchwartz : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  ajcAdjointIntertwinerSchwartz.comp (matOpCLM (liftConstMatOp sigmaY))
theorem ajcEquivAdjointIntertwinerSchwartz_def : ajcEquivAdjointIntertwinerSchwartz =
    ajcAdjointIntertwinerSchwartz.comp (matOpCLM (liftConstMatOp sigmaY)) := by rfl

/-- Formal `L²(ℝ; ℂ)²` adjointness between `S ∘ L` and `L⁺ ∘ S` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_ajcEquivIntertwiner (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (ajcEquivIntertwinerSchwartz v)) =
      inner ℂ (toSpinorLpCLM (ajcEquivAdjointIntertwinerSchwartz u)) (toSpinorLpCLM v) := by
  let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
  rw [ajcEquivIntertwinerSchwartz_def, ajcEquivAdjointIntertwinerSchwartz_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hSu : S (S u) = u :=
    congrArg (fun T : SpinorSchwartz →L[ℂ] SpinorSchwartz ↦ T u) sigmaYOp_comp_self
  calc inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (S (ajcIntertwinerSchwartz v)))
      = inner ℂ (toSpinorLpCLM (S (S u))) (toSpinorLpCLM (S (ajcIntertwinerSchwartz v))) := by
          rw [hSu]
    _ = inner ℂ (toSpinorLpCLM (S u)) (toSpinorLpCLM (ajcIntertwinerSchwartz v)) :=
          inner_toSpinorLp_sigmaY (S u) (ajcIntertwinerSchwartz v)
    _ = inner ℂ (toSpinorLpCLM (ajcAdjointIntertwinerSchwartz (S u))) (toSpinorLpCLM v) :=
          inner_toSpinorLp_ajcIntertwiner (S u) v

/-- Factorization `(L⁺ ∘ S) ∘ (S ∘ L) = N_e` on `SpinorSchwartz`. -/
theorem ajcEquivAdjointIntertwinerSchwartz_comp_ajcEquivIntertwinerSchwartz :
    ajcEquivAdjointIntertwinerSchwartz.comp ajcEquivIntertwinerSchwartz =
      excitationNumberSchwartzOp := by
  let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
  calc ajcEquivAdjointIntertwinerSchwartz.comp ajcEquivIntertwinerSchwartz
      = ajcAdjointIntertwinerSchwartz.comp ((S.comp S).comp ajcIntertwinerSchwartz) := by
          rw [ajcEquivAdjointIntertwinerSchwartz_def, ajcEquivIntertwinerSchwartz_def]
          dsimp only [S]; simp only [ContinuousLinearMap.comp_assoc]
    _ = excitationNumberSchwartzOp := by
          rw [sigmaYOp_comp_self, ContinuousLinearMap.id_comp,
            ajcAdjointIntertwinerSchwartz_comp_ajcIntertwinerSchwartz]

/-- Vertical intertwining `(S ∘ L) H_JC(δ, λ) = H_JC(-δ, λ) (S ∘ L)` on `SpinorSchwartz`. -/
theorem ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp (δ lam : ℂ) :
    ajcEquivIntertwinerSchwartz.comp (jcSchwartzOp δ lam) =
      (jcSchwartzOp (-δ) lam).comp ajcEquivIntertwinerSchwartz := by
  let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
  have hS : S.comp (ajcSchwartzOp δ lam) = (jcSchwartzOp (-δ) lam).comp S := by
    calc S.comp (ajcSchwartzOp δ lam)
        = (S.comp (ajcSchwartzOp δ lam)).comp (S.comp S) := by
            rw [sigmaYOp_comp_self, ContinuousLinearMap.comp_id]
      _ = ((S.comp (ajcSchwartzOp δ lam)).comp S).comp S := by
            rw [← ContinuousLinearMap.comp_assoc]
      _ = (jcSchwartzOp (-δ) lam).comp S := by rw [sigmaY_conj_ajcSchwartzOp δ lam]
  calc ajcEquivIntertwinerSchwartz.comp (jcSchwartzOp δ lam)
      = S.comp (ajcIntertwinerSchwartz.comp (jcSchwartzOp δ lam)) := by
          rw [ajcEquivIntertwinerSchwartz_def, ContinuousLinearMap.comp_assoc]
    _ = (S.comp (ajcSchwartzOp δ lam)).comp ajcIntertwinerSchwartz := by
          rw [ajcIntertwinerSchwartz_comp_jcSchwartzOp, ← ContinuousLinearMap.comp_assoc]
    _ = (jcSchwartzOp (-δ) lam).comp ajcEquivIntertwinerSchwartz := by
          rw [hS, ContinuousLinearMap.comp_assoc, ajcEquivIntertwinerSchwartz_def]

/-- Vertical intertwining `(S ∘ L) H_JC(δ, λ) = H_JC(-δ, λ) (S ∘ L)` on `SpinorSmooth Ω`. -/
theorem ajcEquivIntertwinerSmooth_comp_jcSmoothOp (Ω : Opens ℝ) (δ lam : ℂ) :
    (ajcEquivIntertwinerSmooth Ω).comp (jcSmoothOp Ω δ lam) =
      (jcSmoothOp Ω (-δ) lam).comp (ajcEquivIntertwinerSmooth Ω) := by
  let S := matOpCLM (liftConstMatOp (V := SmoothMap Ω ℂ) sigmaY)
  have hS : S.comp (ajcSmoothOp Ω δ lam) = (jcSmoothOp Ω (-δ) lam).comp S := by
    calc S.comp (ajcSmoothOp Ω δ lam)
        = (S.comp (ajcSmoothOp Ω δ lam)).comp (S.comp S) := by
            rw [sigmaYOp_comp_self, ContinuousLinearMap.comp_id]
      _ = ((S.comp (ajcSmoothOp Ω δ lam)).comp S).comp S := by
            rw [← ContinuousLinearMap.comp_assoc]
      _ = (jcSmoothOp Ω (-δ) lam).comp S := by rw [sigmaY_conj_ajcSmoothOp Ω δ lam]
  calc (ajcEquivIntertwinerSmooth Ω).comp (jcSmoothOp Ω δ lam)
      = S.comp ((ajcIntertwinerSmooth Ω).comp (jcSmoothOp Ω δ lam)) := by
          rw [ajcEquivIntertwinerSmooth_def, ContinuousLinearMap.comp_assoc]
    _ = (S.comp (ajcSmoothOp Ω δ lam)).comp (ajcIntertwinerSmooth Ω) := by
          rw [ajcIntertwinerSmooth_comp_jcSmoothOp, ← ContinuousLinearMap.comp_assoc]
    _ = (jcSmoothOp Ω (-δ) lam).comp (ajcEquivIntertwinerSmooth Ω) := by
          rw [hS, ContinuousLinearMap.comp_assoc, ajcEquivIntertwinerSmooth_def]

/-- Left vertical intertwining `(S ∘ L) \widetilde H_JC^{(1)} = \widetilde H_aJC^{(1)} (S ∘ L)`
on `SpinorSchwartz`. -/
theorem ajcEquivIntertwinerSchwartz_comp_nonphysPartner1SchwartzOp (δ lam : ℝ) :
    ajcEquivIntertwinerSchwartz.comp (nonphysPartner1SchwartzOp δ lam) =
      (nonphysPartner2SchwartzOp δ lam).comp ajcEquivIntertwinerSchwartz := by
  rw [nonphysPartner1SchwartzOp_def, nonphysPartner2SchwartzOp_def]
  exact intertwine_sub_id
    (ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ))

/-- Left vertical intertwining `(S ∘ L) \widetilde H_JC^{(1)} = \widetilde H_aJC^{(1)} (S ∘ L)`
on `SpinorSmooth Ω`. -/
theorem ajcEquivIntertwinerSmooth_comp_nonphysPartner1SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) :
    (ajcEquivIntertwinerSmooth Ω).comp (nonphysPartner1SmoothOp Ω δ lam) =
      (nonphysPartner2SmoothOp Ω δ lam).comp (ajcEquivIntertwinerSmooth Ω) := by
  rw [nonphysPartner1SmoothOp_def, nonphysPartner2SmoothOp_def]
  exact intertwine_sub_id
    (ajcEquivIntertwinerSmooth_comp_jcSmoothOp Ω (Real.sqrt (δ ^ 2 - lam ^ 2) : ℂ) (lam : ℂ))

/-- Right vertical intertwining `(S ∘ L) \widetilde H_JC^{(-1)} = \widetilde H_aJC^{(-1)} (S ∘ L)`
on `SpinorSchwartz`. -/
theorem ajcEquivIntertwinerSchwartz_comp_physPartner3SchwartzOp (δ lam : ℝ) :
    ajcEquivIntertwinerSchwartz.comp (physPartner3SchwartzOp δ lam) =
      (physPartner4SchwartzOp δ lam).comp ajcEquivIntertwinerSchwartz := by
  rw [physPartner3SchwartzOp_def, physPartner4SchwartzOp_def]
  exact intertwine_add_id
    (ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ))

/-- Right vertical intertwining `(S ∘ L) \widetilde H_JC^{(-1)} = \widetilde H_aJC^{(-1)} (S ∘ L)`
on `SpinorSmooth Ω`. -/
theorem ajcEquivIntertwinerSmooth_comp_physPartner3SmoothOp (Ω : Opens ℝ) (δ lam : ℝ) :
    (ajcEquivIntertwinerSmooth Ω).comp (physPartner3SmoothOp Ω δ lam) =
      (physPartner4SmoothOp Ω δ lam).comp (ajcEquivIntertwinerSmooth Ω) := by
  rw [physPartner3SmoothOp_def, physPartner4SmoothOp_def]
  exact intertwine_add_id
    (ajcEquivIntertwinerSmooth_comp_jcSmoothOp Ω (Real.sqrt (δ ^ 2 + lam ^ 2) : ℂ) (lam : ℂ))

@[simp] theorem nonphysPartner2SchwartzOp_neg (δ lam : ℝ) :
    nonphysPartner2SchwartzOp (-δ) lam = nonphysPartner2SchwartzOp δ lam := by
  rw [nonphysPartner2SchwartzOp_def, nonphysPartner2SchwartzOp_def, neg_sq]
@[simp] theorem nonphysPartner2SmoothOp_neg (Ω : Opens ℝ) (δ lam : ℝ) :
    nonphysPartner2SmoothOp Ω (-δ) lam = nonphysPartner2SmoothOp Ω δ lam := by
  rw [nonphysPartner2SmoothOp_def, nonphysPartner2SmoothOp_def, neg_sq]
@[simp] theorem physPartner4SchwartzOp_neg (δ lam : ℝ) :
    physPartner4SchwartzOp (-δ) lam = physPartner4SchwartzOp δ lam := by
  rw [physPartner4SchwartzOp_def, physPartner4SchwartzOp_def, neg_sq]
@[simp] theorem physPartner4SmoothOp_neg (Ω : Opens ℝ) (δ lam : ℝ) :
    physPartner4SmoothOp Ω (-δ) lam = physPartner4SmoothOp Ω δ lam := by
  rw [physPartner4SmoothOp_def, physPartner4SmoothOp_def, neg_sq]

/-- Bottom-left intertwining `L₂(-δ, λ) H_JC(-δ, λ) = \widetilde H_aJC^{(1)} L₂(-δ, λ)`
on `SpinorSchwartz`. -/
theorem nonphysIntertwiner2Schwartz_neg_comp_jcSchwartzOp (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner2Schwartz (-δ) lam).comp (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)) =
      (nonphysPartner2SchwartzOp δ lam).comp (nonphysIntertwiner2Schwartz (-δ) lam) := by
  simpa only [Complex.ofReal_neg, nonphysPartner2SchwartzOp_neg] using
    nonphysIntertwiner2Schwartz_comp_jcSchwartzOp (-δ) hlam (by simpa [neg_sq] using hle)

/-- Bottom-left intertwining `L₂(-δ, λ) H_JC(-δ, λ) = \widetilde H_aJC^{(1)} L₂(-δ, λ)`
on `SpinorSmooth Ω`. -/
theorem nonphysIntertwiner2Smooth_neg_comp_jcSmoothOp (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner2Smooth Ω (-δ) lam).comp (jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ)) =
      (nonphysPartner2SmoothOp Ω δ lam).comp (nonphysIntertwiner2Smooth Ω (-δ) lam) := by
  simpa only [Complex.ofReal_neg, nonphysPartner2SmoothOp_neg] using
    nonphysIntertwiner2Smooth_comp_jcSmoothOp Ω (-δ) hlam (by simpa [neg_sq] using hle)

/-- Bottom-right intertwining `L₄(-δ, λ) H_JC(-δ, λ) = \widetilde H_aJC^{(-1)} L₄(-δ, λ)`
on `SpinorSchwartz`. -/
theorem physIntertwiner4Schwartz_neg_comp_jcSchwartzOp (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (physIntertwiner4Schwartz (-δ) lam).comp (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)) =
      (physPartner4SchwartzOp δ lam).comp (physIntertwiner4Schwartz (-δ) lam) := by
  simpa only [Complex.ofReal_neg, physPartner4SchwartzOp_neg] using
    physIntertwiner4Schwartz_comp_jcSchwartzOp (-δ) hlam

/-- Bottom-right intertwining `L₄(-δ, λ) H_JC(-δ, λ) = \widetilde H_aJC^{(-1)} L₄(-δ, λ)`
on `SpinorSmooth Ω`. -/
theorem physIntertwiner4Smooth_neg_comp_jcSmoothOp (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (physIntertwiner4Smooth Ω (-δ) lam).comp (jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ)) =
      (physPartner4SmoothOp Ω δ lam).comp (physIntertwiner4Smooth Ω (-δ) lam) := by
  simpa only [Complex.ofReal_neg, physPartner4SmoothOp_neg] using
    physIntertwiner4Smooth_comp_jcSmoothOp Ω (-δ) hlam

/-- Complete nine-arrow SUSY partner intertwining diagram among the six Hamiltonians
`H_JC^{(1)}`, `H_JC(δ)`, `\widetilde H_JC^{(-1)}`, `\widetilde H_aJC^{(1)}`, `H_JC(-δ)`, and
`\widetilde H_aJC^{(-1)}` on `SpinorSchwartz` for `λ ≠ 0` and `λ² ≤ δ²`. -/
theorem fig7_partner_diagram_schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner1Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
        (nonphysPartner1SchwartzOp δ lam).comp (nonphysIntertwiner1Schwartz δ lam) ∧
      (physIntertwiner3Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
        (physPartner3SchwartzOp δ lam).comp (physIntertwiner3Schwartz δ lam) ∧
      (nonphysIntertwiner2Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
        (nonphysPartner2SchwartzOp δ lam).comp (nonphysIntertwiner2Schwartz δ lam) ∧
      (physIntertwiner4Schwartz δ lam).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
        (physPartner4SchwartzOp δ lam).comp (physIntertwiner4Schwartz δ lam) ∧
      ajcEquivIntertwinerSchwartz.comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
        (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)).comp ajcEquivIntertwinerSchwartz ∧
      ajcEquivIntertwinerSchwartz.comp (nonphysPartner1SchwartzOp δ lam) =
        (nonphysPartner2SchwartzOp δ lam).comp ajcEquivIntertwinerSchwartz ∧
      ajcEquivIntertwinerSchwartz.comp (physPartner3SchwartzOp δ lam) =
        (physPartner4SchwartzOp δ lam).comp ajcEquivIntertwinerSchwartz ∧
      (nonphysIntertwiner2Schwartz (-δ) lam).comp (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)) =
        (nonphysPartner2SchwartzOp δ lam).comp (nonphysIntertwiner2Schwartz (-δ) lam) ∧
      (physIntertwiner4Schwartz (-δ) lam).comp (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)) =
        (physPartner4SchwartzOp δ lam).comp (physIntertwiner4Schwartz (-δ) lam) :=
  ⟨nonphysIntertwiner1Schwartz_comp_jcSchwartzOp δ hlam hle,
    physIntertwiner3Schwartz_comp_jcSchwartzOp δ hlam,
    nonphysIntertwiner2Schwartz_comp_jcSchwartzOp δ hlam hle,
    physIntertwiner4Schwartz_comp_jcSchwartzOp δ hlam,
    ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp (δ : ℂ) (lam : ℂ),
    ajcEquivIntertwinerSchwartz_comp_nonphysPartner1SchwartzOp δ lam,
    ajcEquivIntertwinerSchwartz_comp_physPartner3SchwartzOp δ lam,
    nonphysIntertwiner2Schwartz_neg_comp_jcSchwartzOp δ hlam hle,
    physIntertwiner4Schwartz_neg_comp_jcSchwartzOp δ hlam⟩

/-- Complete nine-arrow SUSY partner intertwining diagram among the six partner Hamiltonians on
`SpinorSmooth Ω` for every open subset `Ω ⊆ ℝ`, `λ ≠ 0`, and `λ² ≤ δ²`. -/
theorem fig7_partner_diagram_smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hle : lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner1Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
        (nonphysPartner1SmoothOp Ω δ lam).comp (nonphysIntertwiner1Smooth Ω δ lam) ∧
      (physIntertwiner3Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
        (physPartner3SmoothOp Ω δ lam).comp (physIntertwiner3Smooth Ω δ lam) ∧
      (nonphysIntertwiner2Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
        (nonphysPartner2SmoothOp Ω δ lam).comp (nonphysIntertwiner2Smooth Ω δ lam) ∧
      (physIntertwiner4Smooth Ω δ lam).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
        (physPartner4SmoothOp Ω δ lam).comp (physIntertwiner4Smooth Ω δ lam) ∧
      (ajcEquivIntertwinerSmooth Ω).comp (jcSmoothOp Ω (δ : ℂ) (lam : ℂ)) =
        (jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ)).comp (ajcEquivIntertwinerSmooth Ω) ∧
      (ajcEquivIntertwinerSmooth Ω).comp (nonphysPartner1SmoothOp Ω δ lam) =
        (nonphysPartner2SmoothOp Ω δ lam).comp (ajcEquivIntertwinerSmooth Ω) ∧
      (ajcEquivIntertwinerSmooth Ω).comp (physPartner3SmoothOp Ω δ lam) =
        (physPartner4SmoothOp Ω δ lam).comp (ajcEquivIntertwinerSmooth Ω) ∧
      (nonphysIntertwiner2Smooth Ω (-δ) lam).comp (jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ)) =
        (nonphysPartner2SmoothOp Ω δ lam).comp (nonphysIntertwiner2Smooth Ω (-δ) lam) ∧
      (physIntertwiner4Smooth Ω (-δ) lam).comp (jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ)) =
        (physPartner4SmoothOp Ω δ lam).comp (physIntertwiner4Smooth Ω (-δ) lam) :=
  ⟨nonphysIntertwiner1Smooth_comp_jcSmoothOp Ω δ hlam hle,
    physIntertwiner3Smooth_comp_jcSmoothOp Ω δ hlam,
    nonphysIntertwiner2Smooth_comp_jcSmoothOp Ω δ hlam hle,
    physIntertwiner4Smooth_comp_jcSmoothOp Ω δ hlam,
    ajcEquivIntertwinerSmooth_comp_jcSmoothOp Ω (δ : ℂ) (lam : ℂ),
    ajcEquivIntertwinerSmooth_comp_nonphysPartner1SmoothOp Ω δ lam,
    ajcEquivIntertwinerSmooth_comp_physPartner3SmoothOp Ω δ lam,
    nonphysIntertwiner2Smooth_neg_comp_jcSmoothOp Ω δ hlam hle,
    physIntertwiner4Smooth_neg_comp_jcSmoothOp Ω δ hlam⟩

end PartnerDiagram

/-! ### 2. Iterated Jaynes-Cummings and Anti-Jaynes-Cummings Hierarchies -/

section IteratedHierarchies

/-- Positive-index iterated JC partner Hamiltonian
`H_JC^{(n)} = H_JC(√(δ² - n λ²), λ) - n I` on `SpinorSchwartz`. -/
def jcHierarchyPosSchwartzOp (δ lam : ℝ) (n : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
    (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz
theorem jcHierarchyPosSchwartzOp_def (δ lam : ℝ) (n : ℕ) : jcHierarchyPosSchwartzOp δ lam n =
    jcSchwartzOp (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
      (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem jcHierarchyPosSchwartzOp_apply_zero (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : jcHierarchyPosSchwartzOp δ lam n u 0 =
      antiNumberSchwartzCLM (u 0) + (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) • u 0 +
        (lam : ℂ) • annihSchwartzCLM (u 1) - (n : ℂ) • u 0 := by
  rw [jcHierarchyPosSchwartzOp_def]; simp
@[simp, grind =] theorem jcHierarchyPosSchwartzOp_apply_one (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : jcHierarchyPosSchwartzOp δ lam n u 1 =
      (lam : ℂ) • creatSchwartzCLM (u 0) +
        (numberSchwartzCLM (u 1) - (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) • u 1) -
        (n : ℂ) • u 1 := by
  rw [jcHierarchyPosSchwartzOp_def]; simp

/-- Positive-index iterated JC partner Hamiltonian `H_JC^{(n)}` on `SpinorSmooth Ω`. -/
def jcHierarchyPosSmoothOp (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
    (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem jcHierarchyPosSmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    jcHierarchyPosSmoothOp Ω δ lam n =
      jcSmoothOp Ω (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
        (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by rfl
@[simp] theorem toSpinorSmoothTopCLM_jcHierarchyPosSchwartzOp (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (jcHierarchyPosSchwartzOp δ lam n u) =
      jcHierarchyPosSmoothOp ⊤ δ lam n (toSpinorSmoothTopCLM u) := by
  rw [jcHierarchyPosSchwartzOp_def, jcHierarchyPosSmoothOp_def]; simp [map_sub, map_smul]

/-- Negative-index iterated JC partner Hamiltonian
`H_JC^{(-n)} = H_JC(√(δ² + n λ²), λ) + n I` on `SpinorSchwartz`. -/
def jcHierarchyNegSchwartzOp (δ lam : ℝ) (n : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
    (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz
theorem jcHierarchyNegSchwartzOp_def (δ lam : ℝ) (n : ℕ) : jcHierarchyNegSchwartzOp δ lam n =
    jcSchwartzOp (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
      (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem jcHierarchyNegSchwartzOp_apply_zero (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : jcHierarchyNegSchwartzOp δ lam n u 0 =
      antiNumberSchwartzCLM (u 0) + (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) • u 0 +
        (lam : ℂ) • annihSchwartzCLM (u 1) + (n : ℂ) • u 0 := by
  rw [jcHierarchyNegSchwartzOp_def]; simp
@[simp, grind =] theorem jcHierarchyNegSchwartzOp_apply_one (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : jcHierarchyNegSchwartzOp δ lam n u 1 =
      (lam : ℂ) • creatSchwartzCLM (u 0) +
        (numberSchwartzCLM (u 1) - (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) • u 1) +
        (n : ℂ) • u 1 := by
  rw [jcHierarchyNegSchwartzOp_def]; simp

/-- Negative-index iterated JC partner Hamiltonian `H_JC^{(-n)}` on `SpinorSmooth Ω`. -/
def jcHierarchyNegSmoothOp (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
    (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem jcHierarchyNegSmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    jcHierarchyNegSmoothOp Ω δ lam n =
      jcSmoothOp Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
        (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by rfl
@[simp] theorem toSpinorSmoothTopCLM_jcHierarchyNegSchwartzOp (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (jcHierarchyNegSchwartzOp δ lam n u) =
      jcHierarchyNegSmoothOp ⊤ δ lam n (toSpinorSmoothTopCLM u) := by
  rw [jcHierarchyNegSchwartzOp_def, jcHierarchyNegSmoothOp_def]; simp [map_add, map_smul]

/-- Positive-index iterated anti-JC partner Hamiltonian
`H_aJC^{(n)} = H_JC(-√(δ² - n λ²), λ) - n I` on `SpinorSchwartz`. -/
def ajcHierarchyPosSchwartzOp (δ lam : ℝ) (n : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
    (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz
theorem ajcHierarchyPosSchwartzOp_def (δ lam : ℝ) (n : ℕ) : ajcHierarchyPosSchwartzOp δ lam n =
    jcSchwartzOp (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
      (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem ajcHierarchyPosSchwartzOp_apply_zero (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : ajcHierarchyPosSchwartzOp δ lam n u 0 =
      antiNumberSchwartzCLM (u 0) + (-(Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ)) • u 0 +
        (lam : ℂ) • annihSchwartzCLM (u 1) - (n : ℂ) • u 0 := by
  rw [ajcHierarchyPosSchwartzOp_def]; simp
@[simp, grind =] theorem ajcHierarchyPosSchwartzOp_apply_one (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : ajcHierarchyPosSchwartzOp δ lam n u 1 =
      (lam : ℂ) • creatSchwartzCLM (u 0) +
        (numberSchwartzCLM (u 1) - (-(Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ)) • u 1) -
        (n : ℂ) • u 1 := by
  rw [ajcHierarchyPosSchwartzOp_def]; simp

/-- Positive-index iterated anti-JC partner Hamiltonian `H_aJC^{(n)}` on `SpinorSmooth Ω`. -/
def ajcHierarchyPosSmoothOp (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
    (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem ajcHierarchyPosSmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyPosSmoothOp Ω δ lam n =
      jcSmoothOp Ω (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
        (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by rfl
@[simp] theorem toSpinorSmoothTopCLM_ajcHierarchyPosSchwartzOp (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (ajcHierarchyPosSchwartzOp δ lam n u) =
      ajcHierarchyPosSmoothOp ⊤ δ lam n (toSpinorSmoothTopCLM u) := by
  rw [ajcHierarchyPosSchwartzOp_def, ajcHierarchyPosSmoothOp_def]; simp [map_sub, map_smul]

/-- Negative-index iterated anti-JC partner Hamiltonian
`H_aJC^{(-n)} = H_JC(-√(δ² + n λ²), λ) + n I` on `SpinorSchwartz`. -/
def ajcHierarchyNegSchwartzOp (δ lam : ℝ) (n : ℕ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  jcSchwartzOp (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
    (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz
theorem ajcHierarchyNegSchwartzOp_def (δ lam : ℝ) (n : ℕ) : ajcHierarchyNegSchwartzOp δ lam n =
    jcSchwartzOp (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
      (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem ajcHierarchyNegSchwartzOp_apply_zero (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : ajcHierarchyNegSchwartzOp δ lam n u 0 =
      antiNumberSchwartzCLM (u 0) + (-(Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ)) • u 0 +
        (lam : ℂ) • annihSchwartzCLM (u 1) + (n : ℂ) • u 0 := by
  rw [ajcHierarchyNegSchwartzOp_def]; simp
@[simp, grind =] theorem ajcHierarchyNegSchwartzOp_apply_one (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : ajcHierarchyNegSchwartzOp δ lam n u 1 =
      (lam : ℂ) • creatSchwartzCLM (u 0) +
        (numberSchwartzCLM (u 1) - (-(Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ)) • u 1) +
        (n : ℂ) • u 1 := by
  rw [ajcHierarchyNegSchwartzOp_def]; simp

/-- Negative-index iterated anti-JC partner Hamiltonian `H_aJC^{(-n)}` on `SpinorSmooth Ω`. -/
def ajcHierarchyNegSmoothOp (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  jcSmoothOp Ω (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
    (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω)
theorem ajcHierarchyNegSmoothOp_def (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyNegSmoothOp Ω δ lam n =
      jcSmoothOp Ω (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
        (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by rfl
@[simp] theorem toSpinorSmoothTopCLM_ajcHierarchyNegSchwartzOp (δ lam : ℝ) (n : ℕ)
    (u : SpinorSchwartz) : toSpinorSmoothTopCLM (ajcHierarchyNegSchwartzOp δ lam n u) =
      ajcHierarchyNegSmoothOp ⊤ δ lam n (toSpinorSmoothTopCLM u) := by
  rw [ajcHierarchyNegSchwartzOp_def, ajcHierarchyNegSmoothOp_def]; simp [map_add, map_smul]

/-- For `δ ≥ 0`, `H_JC^{(0)}` equals `H_JC(δ, λ)` on `SpinorSchwartz`. -/
theorem jcHierarchyPosSchwartzOp_zero {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    jcHierarchyPosSchwartzOp δ lam 0 = jcSchwartzOp (δ : ℂ) (lam : ℂ) := by
  rw [jcHierarchyPosSchwartzOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, `H_JC^{(0)}` equals `H_JC(δ, λ)` on `SpinorSmooth Ω`. -/
theorem jcHierarchyPosSmoothOp_zero (Ω : Opens ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    jcHierarchyPosSmoothOp Ω δ lam 0 = jcSmoothOp Ω (δ : ℂ) (lam : ℂ) := by
  rw [jcHierarchyPosSmoothOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, the negative JC hierarchy at `n = 0` equals `H_JC(δ, λ)` on `SpinorSchwartz`. -/
theorem jcHierarchyNegSchwartzOp_zero {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    jcHierarchyNegSchwartzOp δ lam 0 = jcSchwartzOp (δ : ℂ) (lam : ℂ) := by
  rw [jcHierarchyNegSchwartzOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, the negative JC hierarchy at `n = 0` equals `H_JC(δ, λ)` on `SpinorSmooth Ω`. -/
theorem jcHierarchyNegSmoothOp_zero (Ω : Opens ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    jcHierarchyNegSmoothOp Ω δ lam 0 = jcSmoothOp Ω (δ : ℂ) (lam : ℂ) := by
  rw [jcHierarchyNegSmoothOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, `H_aJC^{(0)}` equals `H_JC(-δ, λ)` on `SpinorSchwartz`. -/
theorem ajcHierarchyPosSchwartzOp_zero {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    ajcHierarchyPosSchwartzOp δ lam 0 = jcSchwartzOp (-(δ : ℂ)) (lam : ℂ) := by
  rw [ajcHierarchyPosSchwartzOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, `H_aJC^{(0)}` equals `H_JC(-δ, λ)` on `SpinorSmooth Ω`. -/
theorem ajcHierarchyPosSmoothOp_zero (Ω : Opens ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    ajcHierarchyPosSmoothOp Ω δ lam 0 = jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ) := by
  rw [ajcHierarchyPosSmoothOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, the negative anti-JC hierarchy at `n = 0` equals `H_JC(-δ, λ)` on
`SpinorSchwartz`. -/
theorem ajcHierarchyNegSchwartzOp_zero {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    ajcHierarchyNegSchwartzOp δ lam 0 = jcSchwartzOp (-(δ : ℂ)) (lam : ℂ) := by
  rw [ajcHierarchyNegSchwartzOp_def]; simp [Real.sqrt_sq hδ]
/-- For `δ ≥ 0`, the negative anti-JC hierarchy at `n = 0` equals `H_JC(-δ, λ)` on
`SpinorSmooth Ω`. -/
theorem ajcHierarchyNegSmoothOp_zero (Ω : Opens ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) :
    ajcHierarchyNegSmoothOp Ω δ lam 0 = jcSmoothOp Ω (-(δ : ℂ)) (lam : ℂ) := by
  rw [ajcHierarchyNegSmoothOp_def]; simp [Real.sqrt_sq hδ]

@[simp] theorem jcHierarchyPosSchwartzOp_one (δ lam : ℝ) :
    jcHierarchyPosSchwartzOp δ lam 1 = nonphysPartner1SchwartzOp δ lam := by
  rw [jcHierarchyPosSchwartzOp_def, nonphysPartner1SchwartzOp_def]; simp
@[simp] theorem jcHierarchyPosSmoothOp_one (Ω : Opens ℝ) (δ lam : ℝ) :
    jcHierarchyPosSmoothOp Ω δ lam 1 = nonphysPartner1SmoothOp Ω δ lam := by
  rw [jcHierarchyPosSmoothOp_def, nonphysPartner1SmoothOp_def]; simp
@[simp] theorem jcHierarchyNegSchwartzOp_one (δ lam : ℝ) :
    jcHierarchyNegSchwartzOp δ lam 1 = physPartner3SchwartzOp δ lam := by
  rw [jcHierarchyNegSchwartzOp_def, physPartner3SchwartzOp_def]; simp
@[simp] theorem jcHierarchyNegSmoothOp_one (Ω : Opens ℝ) (δ lam : ℝ) :
    jcHierarchyNegSmoothOp Ω δ lam 1 = physPartner3SmoothOp Ω δ lam := by
  rw [jcHierarchyNegSmoothOp_def, physPartner3SmoothOp_def]; simp
@[simp] theorem ajcHierarchyPosSchwartzOp_one (δ lam : ℝ) :
    ajcHierarchyPosSchwartzOp δ lam 1 = nonphysPartner2SchwartzOp δ lam := by
  rw [ajcHierarchyPosSchwartzOp_def, nonphysPartner2SchwartzOp_def]; simp
@[simp] theorem ajcHierarchyPosSmoothOp_one (Ω : Opens ℝ) (δ lam : ℝ) :
    ajcHierarchyPosSmoothOp Ω δ lam 1 = nonphysPartner2SmoothOp Ω δ lam := by
  rw [ajcHierarchyPosSmoothOp_def, nonphysPartner2SmoothOp_def]; simp
@[simp] theorem ajcHierarchyNegSchwartzOp_one (δ lam : ℝ) :
    ajcHierarchyNegSchwartzOp δ lam 1 = physPartner4SchwartzOp δ lam := by
  rw [ajcHierarchyNegSchwartzOp_def, physPartner4SchwartzOp_def]; simp
@[simp] theorem ajcHierarchyNegSmoothOp_one (Ω : Opens ℝ) (δ lam : ℝ) :
    ajcHierarchyNegSmoothOp Ω δ lam 1 = physPartner4SmoothOp Ω δ lam := by
  rw [ajcHierarchyNegSmoothOp_def, physPartner4SmoothOp_def]; simp

/-- Unitary `σ_y`-equivalence `σ_y (H_aJC(√(δ² - n λ²), λ) - n I) σ_y = H_aJC^{(n)}`
on `SpinorSchwartz`. -/
theorem sigmaY_conj_ajcSchwartzOp_sub_nat (δ lam : ℝ) (n : ℕ) :
    let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
    (S.comp (ajcSchwartzOp (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
        (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz)).comp S =
      ajcHierarchyPosSchwartzOp δ lam n := by
  intro S; rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    sigmaY_conj_ajcSchwartzOp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_id, sigmaYOp_comp_self, ajcHierarchyPosSchwartzOp_def]

/-- Unitary `σ_y`-equivalence `σ_y (H_aJC(√(δ² - n λ²), λ) - n I) σ_y = H_aJC^{(n)}`
on `SpinorSmooth Ω`. -/
theorem sigmaY_conj_ajcSmoothOp_sub_nat (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    let S := matOpCLM (liftConstMatOp (V := SmoothMap Ω ℂ) sigmaY)
    (S.comp (ajcSmoothOp Ω (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) -
        (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω))).comp S =
      ajcHierarchyPosSmoothOp Ω δ lam n := by
  intro S; rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, sigmaY_conj_ajcSmoothOp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_id,
    sigmaYOp_comp_self, ajcHierarchyPosSmoothOp_def]

/-- Unitary `σ_y`-equivalence `σ_y (H_aJC(√(δ² + n λ²), λ) + n I) σ_y = H_aJC^{(-n)}`
on `SpinorSchwartz`. -/
theorem sigmaY_conj_ajcSchwartzOp_add_nat (δ lam : ℝ) (n : ℕ) :
    let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
    (S.comp (ajcSchwartzOp (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
        (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz)).comp S =
      ajcHierarchyNegSchwartzOp δ lam n := by
  intro S; rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    sigmaY_conj_ajcSchwartzOp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_id, sigmaYOp_comp_self, ajcHierarchyNegSchwartzOp_def]

/-- Unitary `σ_y`-equivalence `σ_y (H_aJC(√(δ² + n λ²), λ) + n I) σ_y = H_aJC^{(-n)}`
on `SpinorSmooth Ω`. -/
theorem sigmaY_conj_ajcSmoothOp_add_nat (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    let S := matOpCLM (liftConstMatOp (V := SmoothMap Ω ℂ) sigmaY)
    (S.comp (ajcSmoothOp Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ) +
        (n : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω))).comp S =
      ajcHierarchyNegSmoothOp Ω δ lam n := by
  intro S; rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, sigmaY_conj_ajcSmoothOp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_id,
    sigmaYOp_comp_self, ajcHierarchyNegSmoothOp_def]

/-- Vertical intertwining `(S ∘ L) H_JC^{(n)} = H_aJC^{(n)} (S ∘ L)` for every `n : ℕ`
on `SpinorSchwartz`. -/
theorem ajcEquivIntertwinerSchwartz_comp_jcHierarchyPosSchwartzOp (δ lam : ℝ) (n : ℕ) :
    ajcEquivIntertwinerSchwartz.comp (jcHierarchyPosSchwartzOp δ lam n) =
      (ajcHierarchyPosSchwartzOp δ lam n).comp ajcEquivIntertwinerSchwartz := by
  rw [jcHierarchyPosSchwartzOp_def, ajcHierarchyPosSchwartzOp_def]
  exact intertwine_sub_smul_id
    (ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp
      (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ)) (n : ℂ)

/-- Vertical intertwining `(S ∘ L) H_JC^{(n)} = H_aJC^{(n)} (S ∘ L)` for every `n : ℕ`
on `SpinorSmooth Ω`. -/
theorem ajcEquivIntertwinerSmooth_comp_jcHierarchyPosSmoothOp (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    (ajcEquivIntertwinerSmooth Ω).comp (jcHierarchyPosSmoothOp Ω δ lam n) =
      (ajcHierarchyPosSmoothOp Ω δ lam n).comp (ajcEquivIntertwinerSmooth Ω) := by
  rw [jcHierarchyPosSmoothOp_def, ajcHierarchyPosSmoothOp_def]
  exact intertwine_sub_smul_id
    (ajcEquivIntertwinerSmooth_comp_jcSmoothOp Ω
      (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ)) (n : ℂ)

/-- Vertical intertwining `(S ∘ L) H_JC^{(-n)} = H_aJC^{(-n)} (S ∘ L)` for every `n : ℕ`
on `SpinorSchwartz`. -/
theorem ajcEquivIntertwinerSchwartz_comp_jcHierarchyNegSchwartzOp (δ lam : ℝ) (n : ℕ) :
    ajcEquivIntertwinerSchwartz.comp (jcHierarchyNegSchwartzOp δ lam n) =
      (ajcHierarchyNegSchwartzOp δ lam n).comp ajcEquivIntertwinerSchwartz := by
  rw [jcHierarchyNegSchwartzOp_def, ajcHierarchyNegSchwartzOp_def]
  exact intertwine_add_smul_id
    (ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp
      (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ)) (n : ℂ)

/-- Vertical intertwining `(S ∘ L) H_JC^{(-n)} = H_aJC^{(-n)} (S ∘ L)` for every `n : ℕ`
on `SpinorSmooth Ω`. -/
theorem ajcEquivIntertwinerSmooth_comp_jcHierarchyNegSmoothOp (Ω : Opens ℝ) (δ lam : ℝ) (n : ℕ) :
    (ajcEquivIntertwinerSmooth Ω).comp (jcHierarchyNegSmoothOp Ω δ lam n) =
      (ajcHierarchyNegSmoothOp Ω δ lam n).comp (ajcEquivIntertwinerSmooth Ω) := by
  rw [jcHierarchyNegSmoothOp_def, ajcHierarchyNegSmoothOp_def]
  exact intertwine_add_smul_id
    (ajcEquivIntertwinerSmooth_comp_jcSmoothOp Ω
      (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) : ℂ) (lam : ℂ)) (n : ℂ)

private lemma pos_step_rad_sq {δ lam : ℝ} {n : ℕ} (hle : ((n + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    lam ^ 2 ≤ Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) ^ 2 ∧
      Real.sqrt (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) ^ 2 - lam ^ 2) =
        Real.sqrt (δ ^ 2 - ((n + 1 : ℕ) : ℝ) * lam ^ 2) := by
  have hn : 0 ≤ δ ^ 2 - (n : ℝ) * lam ^ 2 := by push_cast at hle; nlinarith [sq_nonneg lam]
  rw [Real.sq_sqrt hn]
  exact ⟨by push_cast at hle; linarith, by congr 1; push_cast; ring⟩

private lemma neg_step_rad_sq (δ lam : ℝ) (n : ℕ) :
    Real.sqrt (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) ^ 2 + lam ^ 2) =
      Real.sqrt (δ ^ 2 + ((n + 1 : ℕ) : ℝ) * lam ^ 2) := by
  rw [Real.sq_sqrt (by positivity)]; congr 1; push_cast; ring

private lemma sub_id_sub_nat_smul {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E] (H : E →L[ℂ] E) (n : ℕ) :
    H - ContinuousLinearMap.id ℂ E - (n : ℂ) • ContinuousLinearMap.id ℂ E =
      H - ((n + 1 : ℕ) : ℂ) • ContinuousLinearMap.id ℂ E := by
  rw [sub_sub, Nat.cast_add, Nat.cast_one, add_comm (n : ℂ) 1, add_smul, one_smul]

private lemma add_id_add_nat_smul {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousConstSMul ℂ E] (H : E →L[ℂ] E) (n : ℕ) :
    H + ContinuousLinearMap.id ℂ E + (n : ℂ) • ContinuousLinearMap.id ℂ E =
      H + ((n + 1 : ℕ) : ℂ) • ContinuousLinearMap.id ℂ E := by
  rw [add_assoc, Nat.cast_add, Nat.cast_one, add_comm (n : ℂ) 1, add_smul, one_smul]

/-- One-step positive JC intertwining `L₁(√(δ² - n λ²), λ) H_JC^{(n)} = H_JC^{(n+1)} L₁(...)`
on `SpinorSchwartz` when `λ ≠ 0` and `(n + 1) λ² ≤ δ²`. -/
theorem jcHierarchyPos_step_intertwine_schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hle : ((n + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner1Schwartz (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
        (jcHierarchyPosSchwartzOp δ lam n) =
      (jcHierarchyPosSchwartzOp δ lam (n + 1)).comp
        (nonphysIntertwiner1Schwartz (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam) := by
  obtain ⟨hle', hrad⟩ := pos_step_rad_sq hle
  have h1 := intertwine_sub_smul_id
    (nonphysIntertwiner1Schwartz_comp_jcSchwartzOp _ hlam hle') (n : ℂ)
  rw [nonphysPartner1SchwartzOp_def, hrad, sub_id_sub_nat_smul] at h1
  simpa only [jcHierarchyPosSchwartzOp_def] using h1

/-- One-step positive JC intertwining on `SpinorSmooth Ω` when `λ ≠ 0` and `(n + 1) λ² ≤ δ²`. -/
theorem jcHierarchyPos_step_intertwine_smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} (hle : ((n + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner1Smooth Ω (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
        (jcHierarchyPosSmoothOp Ω δ lam n) =
      (jcHierarchyPosSmoothOp Ω δ lam (n + 1)).comp
        (nonphysIntertwiner1Smooth Ω (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam) := by
  obtain ⟨hle', hrad⟩ := pos_step_rad_sq hle
  have h1 := intertwine_sub_smul_id
    (nonphysIntertwiner1Smooth_comp_jcSmoothOp Ω _ hlam hle') (n : ℂ)
  rw [nonphysPartner1SmoothOp_def, hrad, sub_id_sub_nat_smul] at h1
  simpa only [jcHierarchyPosSmoothOp_def] using h1

/-- One-step negative JC intertwining `L₃(√(δ² + n λ²), λ) H_JC^{(-n)} = H_JC^{(-(n+1))} L₃(...)`
on `SpinorSchwartz` for `λ ≠ 0`. -/
theorem jcHierarchyNeg_step_intertwine_schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    (physIntertwiner3Schwartz (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
        (jcHierarchyNegSchwartzOp δ lam n) =
      (jcHierarchyNegSchwartzOp δ lam (n + 1)).comp
        (physIntertwiner3Schwartz (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam) := by
  have h1 := intertwine_add_smul_id
    (physIntertwiner3Schwartz_comp_jcSchwartzOp (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) hlam)
    (n : ℂ)
  rw [physPartner3SchwartzOp_def, neg_step_rad_sq δ lam n, add_id_add_nat_smul] at h1
  simpa only [jcHierarchyNegSchwartzOp_def] using h1

/-- One-step negative JC intertwining on `SpinorSmooth Ω` for `λ ≠ 0`. -/
theorem jcHierarchyNeg_step_intertwine_smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (n : ℕ) :
    (physIntertwiner3Smooth Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
        (jcHierarchyNegSmoothOp Ω δ lam n) =
      (jcHierarchyNegSmoothOp Ω δ lam (n + 1)).comp
        (physIntertwiner3Smooth Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam) := by
  have h1 := intertwine_add_smul_id
    (physIntertwiner3Smooth_comp_jcSmoothOp Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) hlam)
    (n : ℂ)
  rw [physPartner3SmoothOp_def, neg_step_rad_sq δ lam n, add_id_add_nat_smul] at h1
  simpa only [jcHierarchyNegSmoothOp_def] using h1

/-- One-step positive anti-JC intertwining
`L₂(-√(δ² - n λ²), λ) H_aJC^{(n)} = H_aJC^{(n+1)} L₂(...)` on `SpinorSchwartz`
when `λ ≠ 0` and `(n + 1) λ² ≤ δ²`. -/
theorem ajcHierarchyPos_step_intertwine_schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hle : ((n + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner2Schwartz (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
        (ajcHierarchyPosSchwartzOp δ lam n) =
      (ajcHierarchyPosSchwartzOp δ lam (n + 1)).comp
        (nonphysIntertwiner2Schwartz (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam) := by
  obtain ⟨hle', hrad⟩ := pos_step_rad_sq hle
  have h1 := intertwine_sub_smul_id
    (nonphysIntertwiner2Schwartz_neg_comp_jcSchwartzOp _ hlam hle') (n : ℂ)
  rw [nonphysPartner2SchwartzOp_def, hrad, sub_id_sub_nat_smul] at h1
  simpa only [ajcHierarchyPosSchwartzOp_def] using h1

/-- One-step positive anti-JC intertwining on `SpinorSmooth Ω` when `λ ≠ 0` and
`(n + 1) λ² ≤ δ²`. -/
theorem ajcHierarchyPos_step_intertwine_smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} (hle : ((n + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    (nonphysIntertwiner2Smooth Ω (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
        (ajcHierarchyPosSmoothOp Ω δ lam n) =
      (ajcHierarchyPosSmoothOp Ω δ lam (n + 1)).comp
        (nonphysIntertwiner2Smooth Ω (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam) := by
  obtain ⟨hle', hrad⟩ := pos_step_rad_sq hle
  have h1 := intertwine_sub_smul_id
    (nonphysIntertwiner2Smooth_neg_comp_jcSmoothOp Ω _ hlam hle') (n : ℂ)
  rw [nonphysPartner2SmoothOp_def, hrad, sub_id_sub_nat_smul] at h1
  simpa only [ajcHierarchyPosSmoothOp_def] using h1

/-- One-step negative anti-JC intertwining
`L₄(-√(δ² + n λ²), λ) H_aJC^{(-n)} = H_aJC^{(-(n+1))} L₄(...)` on `SpinorSchwartz`
for `λ ≠ 0`. -/
theorem ajcHierarchyNeg_step_intertwine_schwartz (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    (physIntertwiner4Schwartz (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
        (ajcHierarchyNegSchwartzOp δ lam n) =
      (ajcHierarchyNegSchwartzOp δ lam (n + 1)).comp
        (physIntertwiner4Schwartz (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam) := by
  have h1 := intertwine_add_smul_id
    (physIntertwiner4Schwartz_neg_comp_jcSchwartzOp (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) hlam)
    (n : ℂ)
  rw [physPartner4SchwartzOp_def, neg_step_rad_sq δ lam n, add_id_add_nat_smul] at h1
  simpa only [ajcHierarchyNegSchwartzOp_def] using h1

/-- One-step negative anti-JC intertwining on `SpinorSmooth Ω` for `λ ≠ 0`. -/
theorem ajcHierarchyNeg_step_intertwine_smooth (Ω : Opens ℝ) (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (n : ℕ) :
    (physIntertwiner4Smooth Ω (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
        (ajcHierarchyNegSmoothOp Ω δ lam n) =
      (ajcHierarchyNegSmoothOp Ω δ lam (n + 1)).comp
        (physIntertwiner4Smooth Ω (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam) := by
  have h1 := intertwine_add_smul_id
    (physIntertwiner4Smooth_neg_comp_jcSmoothOp Ω (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) hlam)
    (n : ℂ)
  rw [physPartner4SmoothOp_def, neg_step_rad_sq δ lam n, add_id_add_nat_smul] at h1
  simpa only [ajcHierarchyNegSmoothOp_def] using h1

/-- Recursively composed `n`-step positive JC intertwiner on `SpinorSchwartz`. -/
def jcHierarchyPosIntertwinerSchwartz (δ lam : ℝ) : ℕ → SpinorSchwartz →L[ℂ] SpinorSchwartz
  | 0 => ContinuousLinearMap.id ℂ SpinorSchwartz
  | n + 1 =>
    (nonphysIntertwiner1Schwartz (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
      (jcHierarchyPosIntertwinerSchwartz δ lam n)
@[simp, grind =] theorem jcHierarchyPosIntertwinerSchwartz_zero (δ lam : ℝ) :
    jcHierarchyPosIntertwinerSchwartz δ lam 0 = ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem jcHierarchyPosIntertwinerSchwartz_succ (δ lam : ℝ) (n : ℕ) :
    jcHierarchyPosIntertwinerSchwartz δ lam (n + 1) =
      (nonphysIntertwiner1Schwartz (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
        (jcHierarchyPosIntertwinerSchwartz δ lam n) := by rfl

/-- Recursively composed `n`-step negative JC intertwiner on `SpinorSchwartz`. -/
def jcHierarchyNegIntertwinerSchwartz (δ lam : ℝ) : ℕ → SpinorSchwartz →L[ℂ] SpinorSchwartz
  | 0 => ContinuousLinearMap.id ℂ SpinorSchwartz
  | n + 1 =>
    (physIntertwiner3Schwartz (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
      (jcHierarchyNegIntertwinerSchwartz δ lam n)
@[simp, grind =] theorem jcHierarchyNegIntertwinerSchwartz_zero (δ lam : ℝ) :
    jcHierarchyNegIntertwinerSchwartz δ lam 0 = ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem jcHierarchyNegIntertwinerSchwartz_succ (δ lam : ℝ) (n : ℕ) :
    jcHierarchyNegIntertwinerSchwartz δ lam (n + 1) =
      (physIntertwiner3Schwartz (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
        (jcHierarchyNegIntertwinerSchwartz δ lam n) := by rfl

/-- Recursively composed `n`-step positive anti-JC intertwiner on `SpinorSchwartz`. -/
def ajcHierarchyPosIntertwinerSchwartz (δ lam : ℝ) : ℕ → SpinorSchwartz →L[ℂ] SpinorSchwartz
  | 0 => ContinuousLinearMap.id ℂ SpinorSchwartz
  | n + 1 =>
    (nonphysIntertwiner2Schwartz (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
      (ajcHierarchyPosIntertwinerSchwartz δ lam n)
@[simp, grind =] theorem ajcHierarchyPosIntertwinerSchwartz_zero (δ lam : ℝ) :
    ajcHierarchyPosIntertwinerSchwartz δ lam 0 = ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem ajcHierarchyPosIntertwinerSchwartz_succ (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyPosIntertwinerSchwartz δ lam (n + 1) =
      (nonphysIntertwiner2Schwartz (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam).comp
        (ajcHierarchyPosIntertwinerSchwartz δ lam n) := by rfl

/-- Recursively composed `n`-step negative anti-JC intertwiner on `SpinorSchwartz`. -/
def ajcHierarchyNegIntertwinerSchwartz (δ lam : ℝ) : ℕ → SpinorSchwartz →L[ℂ] SpinorSchwartz
  | 0 => ContinuousLinearMap.id ℂ SpinorSchwartz
  | n + 1 =>
    (physIntertwiner4Schwartz (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
      (ajcHierarchyNegIntertwinerSchwartz δ lam n)
@[simp, grind =] theorem ajcHierarchyNegIntertwinerSchwartz_zero (δ lam : ℝ) :
    ajcHierarchyNegIntertwinerSchwartz δ lam 0 = ContinuousLinearMap.id ℂ SpinorSchwartz := by rfl
@[simp, grind =] theorem ajcHierarchyNegIntertwinerSchwartz_succ (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyNegIntertwinerSchwartz δ lam (n + 1) =
      (physIntertwiner4Schwartz (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam).comp
        (ajcHierarchyNegIntertwinerSchwartz δ lam n) := by rfl

/-- Full `n`-step intertwining from `H_JC(δ, λ)` to `H_JC^{(n)}` for `δ ≥ 0`, `λ ≠ 0`, and
`n λ² ≤ δ²`. -/
theorem jcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (n : ℕ) (hle : (n : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    (jcHierarchyPosIntertwinerSchwartz δ lam n).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (jcHierarchyPosSchwartzOp δ lam n).comp (jcHierarchyPosIntertwinerSchwartz δ lam n) := by
  induction n with
  | zero =>
      rw [jcHierarchyPosIntertwinerSchwartz_zero, jcHierarchyPosSchwartzOp_zero hδ,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  | succ k ih =>
      rw [jcHierarchyPosIntertwinerSchwartz_succ, ContinuousLinearMap.comp_assoc,
        ih (by push_cast at hle; nlinarith [sq_nonneg lam]), ← ContinuousLinearMap.comp_assoc,
        jcHierarchyPos_step_intertwine_schwartz δ hlam hle, ContinuousLinearMap.comp_assoc]

/-- Full `n`-step intertwining from `H_JC(δ, λ)` to `H_JC^{(-n)}` for `δ ≥ 0` and `λ ≠ 0`. -/
theorem jcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (n : ℕ) :
    (jcHierarchyNegIntertwinerSchwartz δ lam n).comp (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (jcHierarchyNegSchwartzOp δ lam n).comp (jcHierarchyNegIntertwinerSchwartz δ lam n) := by
  induction n with
  | zero =>
      rw [jcHierarchyNegIntertwinerSchwartz_zero, jcHierarchyNegSchwartzOp_zero hδ,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  | succ k ih =>
      rw [jcHierarchyNegIntertwinerSchwartz_succ, ContinuousLinearMap.comp_assoc, ih,
        ← ContinuousLinearMap.comp_assoc, jcHierarchyNeg_step_intertwine_schwartz δ hlam k,
        ContinuousLinearMap.comp_assoc]

/-- Full `n`-step intertwining from `H_JC(-δ, λ)` to `H_aJC^{(n)}` for `δ ≥ 0`, `λ ≠ 0`, and
`n λ² ≤ δ²`. -/
theorem ajcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp_neg {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (n : ℕ) (hle : (n : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    (ajcHierarchyPosIntertwinerSchwartz δ lam n).comp (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)) =
      (ajcHierarchyPosSchwartzOp δ lam n).comp (ajcHierarchyPosIntertwinerSchwartz δ lam n) := by
  induction n with
  | zero =>
      rw [ajcHierarchyPosIntertwinerSchwartz_zero, ajcHierarchyPosSchwartzOp_zero hδ,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  | succ k ih =>
      rw [ajcHierarchyPosIntertwinerSchwartz_succ, ContinuousLinearMap.comp_assoc,
        ih (by push_cast at hle; nlinarith [sq_nonneg lam]), ← ContinuousLinearMap.comp_assoc,
        ajcHierarchyPos_step_intertwine_schwartz δ hlam hle, ContinuousLinearMap.comp_assoc]

/-- Full `n`-step intertwining from `H_JC(-δ, λ)` to `H_aJC^{(-n)}` for `δ ≥ 0` and `λ ≠ 0`. -/
theorem ajcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp_neg {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (n : ℕ) :
    (ajcHierarchyNegIntertwinerSchwartz δ lam n).comp (jcSchwartzOp (-(δ : ℂ)) (lam : ℂ)) =
      (ajcHierarchyNegSchwartzOp δ lam n).comp (ajcHierarchyNegIntertwinerSchwartz δ lam n) := by
  induction n with
  | zero =>
      rw [ajcHierarchyNegIntertwinerSchwartz_zero, ajcHierarchyNegSchwartzOp_zero hδ,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  | succ k ih =>
      rw [ajcHierarchyNegIntertwinerSchwartz_succ, ContinuousLinearMap.comp_assoc, ih,
        ← ContinuousLinearMap.comp_assoc, ajcHierarchyNeg_step_intertwine_schwartz δ hlam k,
        ContinuousLinearMap.comp_assoc]

/-- Composed `(n + 1)`-step intertwining from `H_JC(δ, λ)` directly to `H_aJC^{(n)}` via
`S ∘ L`. -/
theorem ajcHierarchyPosIntertwinerSchwartz_comp_ajcEquiv_comp_jcSchwartzOp {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (n : ℕ) (hle : (n : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    ((ajcHierarchyPosIntertwinerSchwartz δ lam n).comp ajcEquivIntertwinerSchwartz).comp
        (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (ajcHierarchyPosSchwartzOp δ lam n).comp
        ((ajcHierarchyPosIntertwinerSchwartz δ lam n).comp ajcEquivIntertwinerSchwartz) := by
  rw [ContinuousLinearMap.comp_assoc, ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp,
    ← ContinuousLinearMap.comp_assoc,
    ajcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp_neg hδ hlam n hle,
    ContinuousLinearMap.comp_assoc]

/-- Composed `(n + 1)`-step intertwining from `H_JC(δ, λ)` directly to `H_aJC^{(-n)}` via
`S ∘ L`. -/
theorem ajcHierarchyNegIntertwinerSchwartz_comp_ajcEquiv_comp_jcSchwartzOp {δ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : lam ≠ 0) (n : ℕ) :
    ((ajcHierarchyNegIntertwinerSchwartz δ lam n).comp ajcEquivIntertwinerSchwartz).comp
        (jcSchwartzOp (δ : ℂ) (lam : ℂ)) =
      (ajcHierarchyNegSchwartzOp δ lam n).comp
        ((ajcHierarchyNegIntertwinerSchwartz δ lam n).comp ajcEquivIntertwinerSchwartz) := by
  rw [ContinuousLinearMap.comp_assoc, ajcEquivIntertwinerSchwartz_comp_jcSchwartzOp,
    ← ContinuousLinearMap.comp_assoc,
    ajcHierarchyNegIntertwinerSchwartz_comp_jcSchwartzOp_neg hδ hlam n,
    ContinuousLinearMap.comp_assoc]

/-- Ground-state energy `-n - √(δ² - n λ²)` of `H_JC^{(n)}`. -/
def jcHierarchyPosGroundEnergy (δ lam : ℝ) (n : ℕ) : ℝ :=
  -(n : ℝ) - Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)
theorem jcHierarchyPosGroundEnergy_def (δ lam : ℝ) (n : ℕ) :
    jcHierarchyPosGroundEnergy δ lam n = -(n : ℝ) - Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) := by rfl

/-- Ground-state energy `-n + √(δ² - n λ²)` of `H_aJC^{(n)}`. -/
def ajcHierarchyPosGroundEnergy (δ lam : ℝ) (n : ℕ) : ℝ :=
  -(n : ℝ) + Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)
theorem ajcHierarchyPosGroundEnergy_def (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyPosGroundEnergy δ lam n =
      -(n : ℝ) + Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) := by rfl

/-- Excited physical energies `(k + 1 - n) ± √(δ² + (k + 1 - n) λ²)` of `H_JC^{(n)}` and
`H_aJC^{(n)}` (`k : ℕ` indexing excitation manifold `m = k + 1 ≥ 1`). -/
def jcHierarchyPosEnergy (δ lam : ℝ) (n k : ℕ) (plus : Bool) : ℝ :=
  (((k + 1 : ℕ) : ℝ) - (n : ℝ)) +
    (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + (((k + 1 : ℕ) : ℝ) - (n : ℝ)) * lam ^ 2)
theorem jcHierarchyPosEnergy_def (δ lam : ℝ) (n k : ℕ) (plus : Bool) :
    jcHierarchyPosEnergy δ lam n k plus = (((k + 1 : ℕ) : ℝ) - (n : ℝ)) +
      (if plus then 1 else -1) *
        Real.sqrt (δ ^ 2 + (((k + 1 : ℕ) : ℝ) - (n : ℝ)) * lam ^ 2) := by rfl

/-- Ground-state energy `n - √(δ² + n λ²)` of `H_JC^{(-n)}`. -/
def jcHierarchyNegGroundEnergy (δ lam : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) - Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)
theorem jcHierarchyNegGroundEnergy_def (δ lam : ℝ) (n : ℕ) :
    jcHierarchyNegGroundEnergy δ lam n = (n : ℝ) - Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) := by rfl

/-- Ground-state energy `n + √(δ² + n λ²)` of `H_aJC^{(-n)}`. -/
def ajcHierarchyNegGroundEnergy (δ lam : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)
theorem ajcHierarchyNegGroundEnergy_def (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyNegGroundEnergy δ lam n = (n : ℝ) + Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2) := by rfl

/-- Excited physical energies `(k + n + 1) ± √(δ² + (k + n + 1) λ²)` of `H_JC^{(-n)}` and
`H_aJC^{(-n)}` (`k : ℕ` indexing excitation manifold `m = k + 1 ≥ 1`). -/
def jcHierarchyNegEnergy (δ lam : ℝ) (n k : ℕ) (plus : Bool) : ℝ :=
  ((k + n + 1 : ℕ) : ℝ) +
    (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + n + 1 : ℕ) : ℝ) * lam ^ 2)
theorem jcHierarchyNegEnergy_def (δ lam : ℝ) (n k : ℕ) (plus : Bool) :
    jcHierarchyNegEnergy δ lam n k plus = ((k + n + 1 : ℕ) : ℝ) +
      (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + n + 1 : ℕ) : ℝ) * lam ^ 2) := by rfl

private lemma sub_nat_smul_eigen (H : SpinorSchwartz →L[ℂ] SpinorSchwartz) (ψ : SpinorSchwartz)
    (n : ℕ) {a b : ℝ} (hH : H ψ = (a : ℂ) • ψ) (hab : b = a - (n : ℝ)) :
    (H - (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) ψ = (b : ℂ) • ψ := by
  rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hH, ← sub_smul, hab,
    Complex.ofReal_sub, Complex.ofReal_natCast]

private lemma add_nat_smul_eigen (H : SpinorSchwartz →L[ℂ] SpinorSchwartz) (ψ : SpinorSchwartz)
    (n : ℕ) {a b : ℝ} (hH : H ψ = (a : ℂ) • ψ) (hab : b = a + (n : ℝ)) :
    (H + (n : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz) ψ = (b : ℂ) • ψ := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, hH, ← add_smul, hab,
    Complex.ofReal_add, Complex.ofReal_natCast]

@[simp, grind =] theorem jcHierarchyPosSchwartzOp_physGroundSchwartz (δ lam : ℝ) (n : ℕ) :
    jcHierarchyPosSchwartzOp δ lam n physGroundSchwartz =
      (jcHierarchyPosGroundEnergy δ lam n : ℂ) • physGroundSchwartz := by
  rw [jcHierarchyPosSchwartzOp_def]
  exact sub_nat_smul_eigen _ _ n
    (jcSchwartzOp_physGroundSchwartz (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam)
    (by rw [jcHierarchyPosGroundEnergy_def, physGroundEnergy_def]; ring)

@[simp, grind =] theorem ajcHierarchyPosSchwartzOp_physGroundSchwartz (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyPosSchwartzOp δ lam n physGroundSchwartz =
      (ajcHierarchyPosGroundEnergy δ lam n : ℂ) • physGroundSchwartz := by
  rw [ajcHierarchyPosSchwartzOp_def, ← Complex.ofReal_neg]
  exact sub_nat_smul_eigen _ _ n
    (jcSchwartzOp_physGroundSchwartz (-Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)) lam)
    (by rw [ajcHierarchyPosGroundEnergy_def, physGroundEnergy_def]; ring)

/-- Exact physical excited eigenvalue equation for `H_JC^{(n)}` when `n λ² ≤ δ²`. -/
theorem jcHierarchyPosSchwartzOp_physStateSchwartz {δ lam : ℝ} {n : ℕ}
    (hle : (n : ℝ) * lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    let d := Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)
    jcHierarchyPosSchwartzOp δ lam n (physStateSchwartz d lam k plus) =
      (jcHierarchyPosEnergy δ lam n k plus : ℂ) • physStateSchwartz d lam k plus := by
  intro d; rw [jcHierarchyPosSchwartzOp_def]
  refine sub_nat_smul_eigen _ _ n (jcSchwartzOp_physStateSchwartz d lam k plus) ?_
  rw [jcHierarchyPosEnergy_def, physEnergy_def, show d ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2 =
    δ ^ 2 + (((k + 1 : ℕ) : ℝ) - (n : ℝ)) * lam ^ 2 by rw [Real.sq_sqrt (sub_nonneg.mpr hle)]; ring]
  ring

/-- Exact physical excited eigenvalue equation for `H_aJC^{(n)}` when `n λ² ≤ δ²`. -/
theorem ajcHierarchyPosSchwartzOp_physStateSchwartz {δ lam : ℝ} {n : ℕ}
    (hle : (n : ℝ) * lam ^ 2 ≤ δ ^ 2) (k : ℕ) (plus : Bool) :
    let d := -Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2)
    ajcHierarchyPosSchwartzOp δ lam n (physStateSchwartz d lam k plus) =
      (jcHierarchyPosEnergy δ lam n k plus : ℂ) • physStateSchwartz d lam k plus := by
  intro d; rw [ajcHierarchyPosSchwartzOp_def, ← Complex.ofReal_neg]
  refine sub_nat_smul_eigen _ _ n (jcSchwartzOp_physStateSchwartz d lam k plus) ?_
  rw [jcHierarchyPosEnergy_def, physEnergy_def, show d ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2 =
    δ ^ 2 + (((k + 1 : ℕ) : ℝ) - (n : ℝ)) * lam ^ 2 by
      rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hle)]; ring]; ring

@[simp, grind =] theorem jcHierarchyNegSchwartzOp_physGroundSchwartz (δ lam : ℝ) (n : ℕ) :
    jcHierarchyNegSchwartzOp δ lam n physGroundSchwartz =
      (jcHierarchyNegGroundEnergy δ lam n : ℂ) • physGroundSchwartz := by
  rw [jcHierarchyNegSchwartzOp_def]
  exact add_nat_smul_eigen _ _ n
    (jcSchwartzOp_physGroundSchwartz (Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam)
    (by rw [jcHierarchyNegGroundEnergy_def, physGroundEnergy_def]; ring)

@[simp, grind =] theorem ajcHierarchyNegSchwartzOp_physGroundSchwartz (δ lam : ℝ) (n : ℕ) :
    ajcHierarchyNegSchwartzOp δ lam n physGroundSchwartz =
      (ajcHierarchyNegGroundEnergy δ lam n : ℂ) • physGroundSchwartz := by
  rw [ajcHierarchyNegSchwartzOp_def, ← Complex.ofReal_neg]
  exact add_nat_smul_eigen _ _ n
    (jcSchwartzOp_physGroundSchwartz (-Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)) lam)
    (by rw [ajcHierarchyNegGroundEnergy_def, physGroundEnergy_def]; ring)

/-- Exact physical excited eigenvalue equation for `H_JC^{(-n)}`. -/
theorem jcHierarchyNegSchwartzOp_physStateSchwartz (δ lam : ℝ) (n k : ℕ) (plus : Bool) :
    let r := Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)
    jcHierarchyNegSchwartzOp δ lam n (physStateSchwartz r lam k plus) =
      (jcHierarchyNegEnergy δ lam n k plus : ℂ) • physStateSchwartz r lam k plus := by
  intro r; rw [jcHierarchyNegSchwartzOp_def]
  refine add_nat_smul_eigen _ _ n (jcSchwartzOp_physStateSchwartz r lam k plus) ?_
  rw [jcHierarchyNegEnergy_def, physEnergy_def, show r ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2 =
    δ ^ 2 + ((k + n + 1 : ℕ) : ℝ) * lam ^ 2 by rw [Real.sq_sqrt (by positivity)]; push_cast; ring]
  push_cast; ring

/-- Exact physical excited eigenvalue equation for `H_aJC^{(-n)}`. -/
theorem ajcHierarchyNegSchwartzOp_physStateSchwartz (δ lam : ℝ) (n k : ℕ) (plus : Bool) :
    let r := -Real.sqrt (δ ^ 2 + (n : ℝ) * lam ^ 2)
    ajcHierarchyNegSchwartzOp δ lam n (physStateSchwartz r lam k plus) =
      (jcHierarchyNegEnergy δ lam n k plus : ℂ) • physStateSchwartz r lam k plus := by
  intro r; rw [ajcHierarchyNegSchwartzOp_def, ← Complex.ofReal_neg]
  refine add_nat_smul_eigen _ _ n (jcSchwartzOp_physStateSchwartz r lam k plus) ?_
  rw [jcHierarchyNegEnergy_def, physEnergy_def, show r ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2 =
    δ ^ 2 + ((k + n + 1 : ℕ) : ℝ) * lam ^ 2 by
      rw [neg_sq, Real.sq_sqrt (by positivity)]; push_cast; ring]; push_cast; ring

/-- Excited energies of `H_JC^{(n)}` shifted up by `n` match `H_JC(δ, λ)` (`2n` extra levels below
`k = n`). -/
theorem jcHierarchyPosEnergy_add_eq_physEnergy (δ lam : ℝ) (n k : ℕ) (plus : Bool) :
    jcHierarchyPosEnergy δ lam n (k + n) plus = physEnergy δ lam k plus := by
  rw [jcHierarchyPosEnergy_def, physEnergy_def,
    show ((k + n + 1 : ℕ) : ℝ) - (n : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]

/-- For `δ ≥ 0` and `n = m + 1 ≥ 1`, the `(m + 1)`-th minus level of `H_JC^{(m+1)}` equals the
ground energy `-δ` of `H_JC(δ)`, leaving `2(m + 1)` extra physical eigenstates (`Ψ₀`,
`2m` states at `0 ≤ k < m`, and `Ψ_{m+1}^+` at energy `+δ`). -/
theorem jcHierarchyPosEnergy_pred_eq_ground {δ : ℝ} (hδ : 0 ≤ δ) (lam : ℝ) (m : ℕ) :
    jcHierarchyPosEnergy δ lam (m + 1) m false = physGroundEnergy δ ∧
      jcHierarchyPosEnergy δ lam (m + 1) m true = δ := by
  rw [jcHierarchyPosEnergy_def, jcHierarchyPosEnergy_def, physGroundEnergy_def]
  simp [Real.sqrt_sq hδ]

/-- Specialization `n = 1`: `jcHierarchyPosEnergy δ lam 1` matches `nonphysPartner1Energy δ lam`. -/
theorem jcHierarchyPosEnergy_one_eq_nonphysPartner1Energy (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    jcHierarchyPosEnergy δ lam 1 k plus = nonphysPartner1Energy δ lam k plus := by
  rw [jcHierarchyPosEnergy_def, nonphysPartner1Energy_def,
    show ((k + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring]

/-- Excited energies of `H_JC^{(-n)}` match `H_JC(δ, λ)` shifted up by `n` (`2n` lost physical
levels). -/
theorem jcHierarchyNegEnergy_eq_physEnergy (δ lam : ℝ) (n k : ℕ) (plus : Bool) :
    jcHierarchyNegEnergy δ lam n k plus = physEnergy δ lam (k + n) plus := by
  rw [jcHierarchyNegEnergy_def, physEnergy_def]

/-- For `n = m + 1 ≥ 1`, the ground energy of `H_JC^{(-(m+1))}` equals `ε_{m+1}^-` and the ground
energy of `H_aJC^{(-(m+1))}` equals `ε_{m+1}^+`, confirming `2(m + 1)` removed physical levels. -/
theorem jcHierarchyNegGroundEnergy_succ_eq_physEnergy (δ lam : ℝ) (m : ℕ) :
    jcHierarchyNegGroundEnergy δ lam (m + 1) = physEnergy δ lam m false ∧
      ajcHierarchyNegGroundEnergy δ lam (m + 1) = physEnergy δ lam m true := by
  rw [jcHierarchyNegGroundEnergy_def, ajcHierarchyNegGroundEnergy_def, physEnergy_def,
    physEnergy_def]
  constructor <;> simp [sub_eq_add_neg]

/-- Resonant endpoint of the positive hierarchy: at `δ = λ √k`, `k` SUSY steps reach the shifted
resonant Hamiltonian `H_JC(0, λ) - k I` on `SpinorSchwartz`. -/
theorem jcHierarchyPosSchwartzOp_resonant_endpoint (lam : ℝ) (k : ℕ) :
    jcHierarchyPosSchwartzOp (lam * Real.sqrt (k : ℝ)) lam k =
      jcSchwartzOp 0 (lam : ℂ) - (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by
  rw [jcHierarchyPosSchwartzOp_def, show (lam * Real.sqrt (k : ℝ)) ^ 2 - (k : ℝ) * lam ^ 2 = 0 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring, Real.sqrt_zero, Complex.ofReal_zero]

/-- Resonant endpoint on `SpinorSmooth Ω`: at `δ = λ √k`, `k` SUSY steps reach
`H_JC(0, λ) - k I`. -/
theorem jcHierarchyPosSmoothOp_resonant_endpoint (Ω : Opens ℝ) (lam : ℝ) (k : ℕ) :
    jcHierarchyPosSmoothOp Ω (lam * Real.sqrt (k : ℝ)) lam k =
      jcSmoothOp Ω 0 (lam : ℂ) - (k : ℂ) • ContinuousLinearMap.id ℂ (SpinorSmooth Ω) := by
  rw [jcHierarchyPosSmoothOp_def, show (lam * Real.sqrt (k : ℝ)) ^ 2 - (k : ℝ) * lam ^ 2 = 0 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring, Real.sqrt_zero, Complex.ofReal_zero]

/-- Starting at resonant detuning `δ = 0`, `k` negative SUSY steps yield
`H_JC(|λ| √k, λ) + k I` on `SpinorSchwartz`. -/
theorem jcHierarchyNegSchwartzOp_zero_detuning (lam : ℝ) (k : ℕ) :
    jcHierarchyNegSchwartzOp 0 lam k =
      jcSchwartzOp ((|lam| * Real.sqrt (k : ℝ) : ℝ) : ℂ) (lam : ℂ) +
        (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by
  rw [jcHierarchyNegSchwartzOp_def, show Real.sqrt (0 ^ 2 + (k : ℝ) * lam ^ 2) =
    |lam| * Real.sqrt (k : ℝ) by rw [show 0 ^ 2 + (k : ℝ) * lam ^ 2 = lam ^ 2 * (k : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs]]

/-- For `λ ≥ 0`, `jcHierarchyNegSchwartzOp 0 λ k = H_JC(λ √k, λ) + k I`. -/
theorem jcHierarchyNegSchwartzOp_zero_detuning_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    jcHierarchyNegSchwartzOp 0 lam k =
      jcSchwartzOp ((lam * Real.sqrt (k : ℝ) : ℝ) : ℂ) (lam : ℂ) +
        (k : ℂ) • ContinuousLinearMap.id ℂ SpinorSchwartz := by
  rw [jcHierarchyNegSchwartzOp_zero_detuning, abs_of_nonneg hlam]

end IteratedHierarchies

/-! ### 3. Three-Partner Spectral Ordering and Benchmark at `(δ = 3, λ = 5 / 4)` -/

section ThreePartnerOrdering

private lemma sqrt_step_sub_lt_one_iff (δ lam : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    Real.sqrt (δ ^ 2 + (m + 1) * lam ^ 2) - Real.sqrt (δ ^ 2 + m * lam ^ 2) < 1 ↔
      lam ^ 2 < 2 * Real.sqrt (δ ^ 2 + m * lam ^ 2) + 1 := by
  set a := Real.sqrt (δ ^ 2 + m * lam ^ 2)
  set b := Real.sqrt (δ ^ 2 + (m + 1) * lam ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = δ ^ 2 + m * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = a ^ 2 + lam ^ 2 := by rw [Real.sq_sqrt (by positivity), ha2]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : b < a + 1 := by linarith
    have hsq : b ^ 2 < (a + 1) ^ 2 := by nlinarith
    nlinarith [hb2]
  · have hsq : b ^ 2 < (a + 1) ^ 2 := by nlinarith [hb2]
    have hlt : b < a + 1 := by nlinarith
    linarith

/-- On the plus branch (`plus = true`), the physical excited spectra of `\widetilde H_JC^{(1)}`,
`H_JC(δ)`, and `\widetilde H_JC^{(-1)}` are strictly increasing unconditionally for all `δ, λ : ℝ`
and `k : ℕ`. -/
theorem three_partner_energy_strict_mono_true (δ lam : ℝ) (k : ℕ) :
    nonphysPartner1Energy δ lam k true < physEnergy δ lam k true ∧
      physEnergy δ lam k true < physPartner3Energy δ lam k true := by
  rw [nonphysPartner1Energy_def, physEnergy_def, physPartner3Energy_def]
  have h1 : Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) ≤
      Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) :=
    Real.sqrt_le_sqrt (by push_cast; nlinarith [sq_nonneg lam])
  have h2 : Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) ≤
      Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) :=
    Real.sqrt_le_sqrt (by push_cast; nlinarith [sq_nonneg lam])
  simp only [↓reduceIte, one_mul]
  push_cast at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Exact characterization on the minus branch (`plus = false`): the `k`-th excited energies
satisfy `\widetilde\varepsilon_k^{(1),-} < \varepsilon_k^{(0),-} <
\widetilde\varepsilon_k^{(-1),-}` if and only if `λ² < 2 √(δ² + k λ²) + 1`. -/
theorem three_partner_energy_strict_mono_false_iff (δ lam : ℝ) (k : ℕ) :
    (nonphysPartner1Energy δ lam k false < physEnergy δ lam k false ∧
        physEnergy δ lam k false < physPartner3Energy δ lam k false) ↔
      lam ^ 2 < 2 * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) + 1 := by
  rw [nonphysPartner1Energy_def, physEnergy_def, physPartner3Energy_def]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hiff1 := sqrt_step_sub_lt_one_iff δ lam (Nat.cast_nonneg k)
  have hiff2 := sqrt_step_sub_lt_one_iff δ lam (Nat.cast_nonneg (k + 1))
  have hle : Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) ≤
      Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) :=
    Real.sqrt_le_sqrt (by push_cast; nlinarith [sq_nonneg lam])
  refine ⟨fun ⟨h1, _⟩ ↦ hiff1.mp (by rw [← hk1]; push_cast at h1 ⊢; linarith), fun h ↦ ?_⟩
  have h1 : Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) -
      Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) < 1 := hk1 ▸ hiff1.mpr h
  have h2 : Real.sqrt (δ ^ 2 + ((k + 2 : ℕ) : ℝ) * lam ^ 2) -
      Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) < 1 := hk2 ▸ hiff2.mpr (by linarith)
  push_cast at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- Sufficient condition for strict spectral ordering
`\widetilde\varepsilon_k^{(1),±} < \varepsilon_k^{(0),±} < \widetilde\varepsilon_k^{(-1),±}`
across both branches: `λ² < 2 √(δ² + k λ²) + 1` (in particular whenever
`λ² ≤ 2 √(δ² + k λ²)` or `λ² ≤ 2 |δ|`). -/
theorem three_partner_energy_strict_mono (δ lam : ℝ) (k : ℕ) (plus : Bool)
    (h : lam ^ 2 < 2 * Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) + 1) :
    nonphysPartner1Energy δ lam k plus < physEnergy δ lam k plus ∧
      physEnergy δ lam k plus < physPartner3Energy δ lam k plus := by
  cases plus
  · exact (three_partner_energy_strict_mono_false_iff δ lam k).mpr h
  · exact three_partner_energy_strict_mono_true δ lam k

/-- Uniform sufficient condition `λ² ≤ 2 |δ|` implying strict spectral ordering across all
excitation indices `k : ℕ` and both branches `plus : Bool` for both JC and anti-JC partner
triples. -/
theorem three_partner_energy_strict_mono_of_le_two_abs {δ lam : ℝ} (h : lam ^ 2 ≤ 2 * |δ|)
    (k : ℕ) (plus : Bool) :
    (nonphysPartner1Energy δ lam k plus < physEnergy δ lam k plus ∧
        physEnergy δ lam k plus < physPartner3Energy δ lam k plus) ∧
      (nonphysPartner2Energy δ lam k plus < physEnergy (-δ) lam k plus ∧
        physEnergy (-δ) lam k plus < physPartner4Energy δ lam k plus) := by
  have habs : |δ| ≤ Real.sqrt (δ ^ 2 + (k : ℝ) * lam ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have h1 := three_partner_energy_strict_mono δ lam k plus (by linarith)
  refine ⟨h1, ?_⟩
  rw [nonphysPartner2Energy_def, show physEnergy (-δ) lam k plus = physEnergy δ lam k plus by
    rw [physEnergy_def, physEnergy_def, neg_sq],
    show physPartner4Energy δ lam k plus = physPartner3Energy δ lam k plus by
    rw [physPartner4Energy_def, physPartner3Energy_def]]
  exact h1

/-- Whenever `λ² < 2 δ - 1` (which entails `δ > 1 / 2` and `λ² < δ²`, so the detuned radicand
`δ² - λ²` is strictly positive), both the three JC ground energies and the three anti-JC ground
energies are strictly increasing. -/
theorem three_ground_energy_strict_mono {δ lam : ℝ} (h : lam ^ 2 < 2 * δ - 1) :
    (nonphysPartner1GroundEnergy δ lam < physGroundEnergy δ ∧
        physGroundEnergy δ < physPartner3GroundEnergy δ lam) ∧
      (nonphysPartner2GroundEnergy δ lam < -physGroundEnergy δ ∧
        -physGroundEnergy δ < physPartner4GroundEnergy δ lam) := by
  have hδpos : (0 : ℝ) < δ := by nlinarith [sq_nonneg lam]
  have hrad_pos : 0 ≤ δ ^ 2 - lam ^ 2 := by nlinarith [sq_nonneg (δ - 1)]
  have h1 : δ - 1 < Real.sqrt (δ ^ 2 - lam ^ 2) := by
    have hsq : (δ - 1) ^ 2 < Real.sqrt (δ ^ 2 - lam ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hrad_pos]; linarith
    nlinarith [Real.sqrt_nonneg (δ ^ 2 - lam ^ 2)]
  have h2 : Real.sqrt (δ ^ 2 + lam ^ 2) < δ + 1 := by
    have hsq : Real.sqrt (δ ^ 2 + lam ^ 2) ^ 2 < (δ + 1) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg (δ ^ 2 + lam ^ 2)]
  have h3 : Real.sqrt (δ ^ 2 - lam ^ 2) ≤ δ :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])).trans_eq (Real.sqrt_sq hδpos.le)
  have h4 : δ ≤ Real.sqrt (δ ^ 2 + lam ^ 2) :=
    (Real.sqrt_sq hδpos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg lam]))
  rw [nonphysPartner1GroundEnergy_def, physGroundEnergy_def, physPartner3GroundEnergy_def,
    nonphysPartner2GroundEnergy_def, neg_neg, physPartner4GroundEnergy_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Concrete three-Hamiltonian spectral ordering at `(δ = 3, λ = 5 / 4)`: every excited level
`k : ℕ`, `plus : Bool` and the ground energies of both the JC triple
`(\widetilde H_JC^{(1)}, H_JC, \widetilde H_JC^{(-1)})` and the anti-JC triple
`(\widetilde H_aJC^{(1)}, \widetilde H_aJC^{(0)}, \widetilde H_aJC^{(-1)})` are strictly ordered,
and the two-step positive hierarchy `H_JC^{(2)}` is non-vacuously intertwined to
`H_JC(3, 5 / 4)`. -/
theorem fig3_three_partner_spectral_ordering :
    (∀ k : ℕ, ∀ plus : Bool,
        nonphysPartner1Energy 3 (5 / 4) k plus < physEnergy 3 (5 / 4) k plus ∧
          physEnergy 3 (5 / 4) k plus < physPartner3Energy 3 (5 / 4) k plus) ∧
      (∀ k : ℕ, ∀ plus : Bool,
        nonphysPartner2Energy 3 (5 / 4) k plus < physEnergy (-3) (5 / 4) k plus ∧
          physEnergy (-3) (5 / 4) k plus < physPartner4Energy 3 (5 / 4) k plus) ∧
      (nonphysPartner1GroundEnergy 3 (5 / 4) < physGroundEnergy 3 ∧
        physGroundEnergy 3 < physPartner3GroundEnergy 3 (5 / 4)) ∧
      (nonphysPartner2GroundEnergy 3 (5 / 4) < -physGroundEnergy 3 ∧
        -physGroundEnergy 3 < physPartner4GroundEnergy 3 (5 / 4)) ∧
      (jcHierarchyPosIntertwinerSchwartz 3 (5 / 4) 2).comp
          (jcSchwartzOp (3 : ℂ) ((5 / 4 : ℝ) : ℂ)) =
        (jcHierarchyPosSchwartzOp 3 (5 / 4) 2).comp
          (jcHierarchyPosIntertwinerSchwartz 3 (5 / 4) 2) := by
  have hle : (5 / 4 : ℝ) ^ 2 ≤ 2 * |(3 : ℝ)| := by norm_num
  have hg := three_ground_energy_strict_mono (δ := 3) (lam := 5 / 4) (by norm_num)
  exact ⟨fun k plus ↦ (three_partner_energy_strict_mono_of_le_two_abs hle k plus).1,
    fun k plus ↦ (three_partner_energy_strict_mono_of_le_two_abs hle k plus).2,
    hg.1, hg.2,
    jcHierarchyPosIntertwinerSchwartz_comp_jcSchwartzOp (by norm_num) (by norm_num) 2
      (by norm_num)⟩

end ThreePartnerOrdering

end Papers.arxiv_2504_19943

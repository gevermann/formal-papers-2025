module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhi Xu, Yifan Guo, Hiroki Kawabe,
   Kentaro Yaji, "Data-driven multifidelity and multiscale topology optimization based on
   phasor-based evolutionary de-homogenization", arXiv:2510.08830 (v1),
   https://arxiv.org/abs/2510.08830. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Optimization.Multiobjective.Basic

/-!
# Latent-Space Evolutionary Optimization, Low-Fidelity Compliance, and VAE Regularization

This module formalizes the mathematical optimization and generative-modeling components of the
multifidelity and multiscale topology optimization framework (MFTD) from Sections 3.1–3.4 of
Shuzhi Xu, Yifan Guo, Hiroki Kawabe, and Kentaro Yaji, *Data-driven multifidelity and multiscale
topology optimization based on phasor-based evolutionary de-homogenization* (`arXiv:2510.08830v1`):

1. **Bi-objective latent-space optimization and NSGA-II non-dominated sorting**
   (Sections 3.1 and 3.3): the bi-objective vector
   `biObjective G_vf G_opt z = ![G_vf z, G_opt z]`,
   strict Pareto dominance `ParetoDominates` on `Fin 2 → ℝ` (irreflexivity, asymmetry, transitivity,
   equivalence with `Pi.lt`, and equivalence between `Multiobjective.IsEfficient` and absence of a
   dominating candidate), and the finite non-dominated front `nonDominatedFront P O` (membership
   characterization, nonemptiness for nonempty finite populations, existence of a dominating elite
   candidate, elitism monotonicity under population inclusion `P ⊆ Q`, and the strict volume–
   performance trade-off along the front).
2. **Low-fidelity linear-elastic equilibrium and compliance optimization** (Section 3.2):
   for a symmetric positive-definite global stiffness matrix `K : Matrix (Fin d) (Fin d) ℝ` and
   external load `F : Fin d → ℝ`, unique solvability of `K *ᵥ U = F` via `U = K⁻¹ *ᵥ F`,
   nonnegativity and strict positivity of structural compliance `F ⬝ᵥ U = U ⬝ᵥ (K *ᵥ U)`, the
   minimum potential energy variational principle
   `K *ᵥ U = F ↔ IsMinOn (fun V ↦ (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V) Set.univ U` with
   uniqueness, and the low-fidelity feasible-set predicate `LowFidelityFeasible`.
3. **VAE reparameterization trick and closed-form Gaussian KL divergence** (Section 3.4):
   the coordinatewise affine reparameterization `vaeReparam μ σ ε`, the exact pushforward law
   `(Measure.pi fun _ ↦ gaussianReal 0 1).map (vaeReparam μ σ) =
     Measure.pi fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg _⟩`,
   the closed-form KL loss `vaeKlLoss μ σ`, its exact identification with `InformationTheory.klDiv`
   in both `ℝ≥0∞` and `ℝ` (`toReal`), nonnegativity and zero-loss characterization, and the
   weighted VAE objective `vaeTotalLoss β recon μ σ` with its lower bound, equality
   characterization, and monotonicity in `β`.
4. **Non-vacuity witnesses**: a 3-candidate Pareto front witness, a `2 × 2` symmetric positive-
   definite equilibrium and compliance witness, and an `N_lat = 2` VAE KL divergence witness.

## Main declarations

- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.biObjective`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.ParetoDominates`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paretoDominates_iff_lt`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.isEfficient_iff_no_paretoDominates`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.nonDominatedFront`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.nonDominatedFront_nonempty`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.exists_dominating_in_nonDominatedFront`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.nonDominatedFront_mono_mem`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.nonDominatedFront_strict_tradeoff`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.existsUnique_equilibrium_of_posDef`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.compliance_nonneg_of_posDef`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.compliance_pos_of_posDef`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.equilibrium_iff_isMinOn_potentialEnergy`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.isMinOn_potentialEnergy_unique`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.LowFidelityFeasible`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeReparam`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.map_vaeReparam_stdGaussian`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeKlLoss`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.klDiv_vaePosterior_prior`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.toReal_klDiv_vaePosterior_prior`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeKlLoss_nonneg`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeKlLoss_eq_zero_iff`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeKlLoss_eq_zero_iff_of_pos`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeTotalLoss`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.recon_le_vaeTotalLoss`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeTotalLoss_eq_recon_iff`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeTotalLoss_mono_beta`.
- `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.nonDominatedFront_threeCandidate_witness`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.lowFidelity_twoByTwo_witness`,
  `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.vaeKlLoss_dimTwo_witness`.

## Source correspondence

Anchored to `main2.tex` (`arXiv:2510.08830v1`, compiled Sections 3.1–3.4):

- Sections 3.1 and 3.3 (Optimization formulation and Selection; Eq. 21):
  `biObjective`, `ParetoDominates`, `paretoDominates_irrefl`, `paretoDominates_asymm`,
  `paretoDominates_trans`, `paretoDominates_iff_lt`, `isEfficient_iff_no_paretoDominates`,
  `nonDominatedFront`, `mem_nonDominatedFront_iff`, `nonDominatedFront_nonempty`,
  `exists_dominating_in_nonDominatedFront`, `nonDominatedFront_mono_mem`,
  `nonDominatedFront_strict_tradeoff`.
- Section 3.2 (Initial design generation; Eq. 22):
  `existsUnique_equilibrium_of_posDef`, `compliance_eq_quadForm`, `compliance_nonneg_of_posDef`,
  `compliance_pos_of_posDef`, `potentialEnergy`, `equilibrium_iff_isMinOn_potentialEnergy`,
  `isMinOn_potentialEnergy_unique`, `LowFidelityFeasible`, `lowFidelityFeasible_iff`.
- Section 3.4 (Crossover; Eqs. 23–25):
  `vaeReparam`, `map_vaeReparam_stdGaussian`, `vaeKlLoss`, `klDiv_vaePosterior_prior`,
  `toReal_klDiv_vaePosterior_prior`, `vaeKlLoss_nonneg`, `vaeKlLoss_eq_zero_iff`,
  `vaeKlLoss_eq_zero_iff_of_pos`, `vaeTotalLoss`, `recon_le_vaeTotalLoss`,
  `vaeTotalLoss_eq_recon_iff`, `vaeTotalLoss_mono_beta`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_08830.EvolutionaryDehomogenization

/-! ### Bi-objective latent-space optimization and NSGA-II non-dominated sorting -/

section BiObjectivePareto

variable {Z : Type*}

/-- Bi-objective evaluation vector `[G_vf(z), G_opt(z)]` pairing the volume fraction `G_vf` and
structural performance objective `G_opt` for a latent-space design `z`. -/
def biObjective (G_vf G_opt : Z → ℝ) (z : Z) : Fin 2 → ℝ :=
  ![G_vf z, G_opt z]

/-- Definitional equality for `biObjective`. -/
theorem biObjective_def (G_vf G_opt : Z → ℝ) (z : Z) :
    biObjective G_vf G_opt z = ![G_vf z, G_opt z] := rfl

@[simp]
theorem biObjective_zero (G_vf G_opt : Z → ℝ) (z : Z) :
    biObjective G_vf G_opt z 0 = G_vf z := rfl

@[simp]
theorem biObjective_one (G_vf G_opt : Z → ℝ) (z : Z) :
    biObjective G_vf G_opt z 1 = G_opt z := rfl

/-- Strict Pareto dominance on `Fin 2 → ℝ`: `u` Pareto-dominates `v` if `u i ≤ v i` in both
objectives and `u i < v i` in at least one objective. -/
def ParetoDominates (u v : Fin 2 → ℝ) : Prop :=
  (∀ i, u i ≤ v i) ∧ ∃ i, u i < v i

/-- Definitional equality for `ParetoDominates`. -/
theorem paretoDominates_def (u v : Fin 2 → ℝ) :
    ParetoDominates u v = ((∀ i, u i ≤ v i) ∧ ∃ i, u i < v i) := rfl

/-- Logical characterization of `ParetoDominates`. -/
@[simp, grind =]
theorem paretoDominates_iff {u v : Fin 2 → ℝ} :
    ParetoDominates u v ↔ (∀ i, u i ≤ v i) ∧ ∃ i, u i < v i := Iff.rfl

/-- `ParetoDominates` on `Fin 2 → ℝ` coincides with strict inequality `<` in `Pi.preorder`. -/
theorem paretoDominates_iff_lt {u v : Fin 2 → ℝ} :
    ParetoDominates u v ↔ u < v := by
  rw [paretoDominates_iff, Pi.lt_def, Pi.le_def]

/-- `ParetoDominates` is irreflexive. -/
theorem paretoDominates_irrefl (u : Fin 2 → ℝ) : ¬ ParetoDominates u u := by
  rw [paretoDominates_iff_lt]
  exact lt_irrefl u

/-- `ParetoDominates` is asymmetric. -/
theorem paretoDominates_asymm {u v : Fin 2 → ℝ} (h : ParetoDominates u v) :
    ¬ ParetoDominates v u := by
  rw [paretoDominates_iff_lt] at h ⊢
  exact lt_asymm h

/-- `ParetoDominates` is transitive. -/
theorem paretoDominates_trans {u v w : Fin 2 → ℝ}
    (huv : ParetoDominates u v) (hvw : ParetoDominates v w) :
    ParetoDominates u w := by
  rw [paretoDominates_iff_lt] at huv hvw ⊢
  exact lt_trans huv hvw

/-- Strong componentwise dominance implies `ParetoDominates`. -/
theorem paretoDominates_of_stronglyDominates {u v : Fin 2 → ℝ}
    (h : Multiobjective.StronglyDominates u v) : ParetoDominates u v :=
  paretoDominates_iff_lt.mpr h.lt

/-- Equivalence between `Multiobjective.IsEfficient` and absence of a Pareto-dominating feasible
candidate. -/
theorem isEfficient_iff_no_paretoDominates {S : Set Z} {O : Z → Fin 2 → ℝ} {zStar : Z} :
    Multiobjective.IsEfficient S O zStar ↔
      zStar ∈ S ∧ ∀ z ∈ S, ¬ ParetoDominates (O z) (O zStar) := by
  simp only [Multiobjective.isEfficient_iff, paretoDominates_iff_lt]

/-- First Pareto non-dominated front of a finite design population `P` under a bi-objective map
`O : Z → Fin 2 → ℝ`, retaining every candidate `z ∈ P` not Pareto-dominated by any member of `P`. -/
noncomputable def nonDominatedFront (P : Finset Z) (O : Z → Fin 2 → ℝ) : Finset Z := by
  classical
  exact P.filter fun z ↦ ∀ w ∈ P, ¬ ParetoDominates (O w) (O z)

/-- Membership characterization for `nonDominatedFront`. -/
theorem mem_nonDominatedFront_iff {P : Finset Z} {O : Z → Fin 2 → ℝ} {z : Z} :
    z ∈ nonDominatedFront P O ↔ z ∈ P ∧ ∀ w ∈ P, ¬ ParetoDominates (O w) (O z) := by
  classical
  simp only [nonDominatedFront, Finset.mem_filter]

/-- Membership in `nonDominatedFront P O` coincides with `Multiobjective.IsEfficient` on `↑P`. -/
theorem mem_nonDominatedFront_iff_isEfficient {P : Finset Z} {O : Z → Fin 2 → ℝ} {z : Z} :
    z ∈ nonDominatedFront P O ↔ Multiobjective.IsEfficient (P : Set Z) O z := by
  rw [mem_nonDominatedFront_iff, isEfficient_iff_no_paretoDominates, Finset.mem_coe]
  simp only [Finset.mem_coe]

/-- Every member of `nonDominatedFront P O` belongs to `P`. -/
theorem nonDominatedFront_subset (P : Finset Z) (O : Z → Fin 2 → ℝ) :
    nonDominatedFront P O ⊆ P := fun _ hz ↦ (mem_nonDominatedFront_iff.mp hz).1

/-- For any finite population `P` and member `z ∈ P`, either `z` lies on the non-dominated front
or some member of the non-dominated front Pareto-dominates `z`. -/
theorem exists_dominating_in_nonDominatedFront {P : Finset Z} {O : Z → Fin 2 → ℝ} {z : Z}
    (hz : z ∈ P) :
    z ∈ nonDominatedFront P O ∨ ∃ w ∈ nonDominatedFront P O, ParetoDominates (O w) (O z) := by
  classical
  let domSet : Z → Finset Z := fun x ↦ P.filter fun y ↦ ParetoDominates (O y) (O x)
  suffices h : ∀ n (x : Z), x ∈ P → (domSet x).card = n →
      x ∈ nonDominatedFront P O ∨ ∃ w ∈ nonDominatedFront P O, ParetoDominates (O w) (O x) from
    h (domSet z).card z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx hcard
    by_cases hfront : ∀ y ∈ P, ¬ ParetoDominates (O y) (O x)
    · exact Or.inl (mem_nonDominatedFront_iff.mpr ⟨hx, hfront⟩)
    · push Not at hfront
      obtain ⟨y, hyP, hyx⟩ := hfront
      have hssub : domSet y ⊂ domSet x := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hyP, hyx⟩,
            fun hyy ↦ paretoDominates_irrefl (O y) (Finset.mem_filter.mp hyy).2⟩
        · intro u hu
          have hu' := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨hu'.1, paretoDominates_trans hu'.2 hyx⟩
      have hlt : (domSet y).card < n := hcard ▸ Finset.card_lt_card hssub
      rcases ih (domSet y).card hlt y hyP rfl with hyF | ⟨w, hwF, hwy⟩
      · exact Or.inr ⟨y, hyF, hyx⟩
      · exact Or.inr ⟨w, hwF, paretoDominates_trans hwy hyx⟩

/-- Every nonempty finite population has a nonempty Pareto non-dominated front. -/
theorem nonDominatedFront_nonempty {P : Finset Z} {O : Z → Fin 2 → ℝ} (hP : P.Nonempty) :
    (nonDominatedFront P O).Nonempty := by
  obtain ⟨z, hz⟩ := hP
  rcases exists_dominating_in_nonDominatedFront (O := O) hz with h | ⟨w, hw, _⟩
  · exact ⟨z, h⟩
  · exact ⟨w, hw⟩

/-- Elitism monotonicity under population inclusion `P ⊆ Q`: any candidate in `P` that remains
non-dominated in the larger population `Q` is already non-dominated in `P`. -/
theorem nonDominatedFront_mono_mem {P Q : Finset Z} {O : Z → Fin 2 → ℝ} (hPQ : P ⊆ Q)
    {z : Z} (hzP : z ∈ P) (hzQ : z ∈ nonDominatedFront Q O) :
    z ∈ nonDominatedFront P O := by
  rw [mem_nonDominatedFront_iff] at hzQ ⊢
  exact ⟨hzP, fun w hwP ↦ hzQ.2 w (hPQ hwP)⟩

/-- Elitism front domination under population inclusion `P ⊆ Q`: every elite candidate from `P`
either remains on the non-dominated front of `Q` or is strictly dominated by a new elite candidate
on the non-dominated front of `Q`. -/
theorem nonDominatedFront_elitism_of_subset {P Q : Finset Z} {O : Z → Fin 2 → ℝ} (hPQ : P ⊆ Q)
    {z : Z} (hzP : z ∈ nonDominatedFront P O) :
    z ∈ nonDominatedFront Q O ∨ ∃ w ∈ nonDominatedFront Q O, ParetoDominates (O w) (O z) :=
  exists_dominating_in_nonDominatedFront (hPQ (nonDominatedFront_subset P O hzP))

/-- Strict trade-off along the bi-objective non-dominated front: if two non-dominated designs
satisfy `G_vf z₁ < G_vf z₂`, then necessarily `G_opt z₂ < G_opt z₁`. -/
theorem nonDominatedFront_strict_tradeoff {P : Finset Z} {G_vf G_opt : Z → ℝ}
    {z₁ z₂ : Z}
    (hz₁ : z₁ ∈ nonDominatedFront P (biObjective G_vf G_opt))
    (hz₂ : z₂ ∈ nonDominatedFront P (biObjective G_vf G_opt))
    (hvf : G_vf z₁ < G_vf z₂) :
    G_opt z₂ < G_opt z₁ := by
  by_contra hle
  push Not at hle
  have hz₁P : z₁ ∈ P := (mem_nonDominatedFront_iff.mp hz₁).1
  have hnotdom := (mem_nonDominatedFront_iff.mp hz₂).2 z₁ hz₁P
  apply hnotdom
  refine ⟨?_, ⟨0, hvf⟩⟩
  intro i
  fin_cases i
  · exact hvf.le
  · exact hle

end BiObjectivePareto

/-! ### Low-fidelity linear-elastic equilibrium and compliance optimization -/

section LowFidelityCompliance

variable {d : ℕ}

/-- Structural total potential energy `Π(V) = (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V` for a global
stiffness matrix `K`, external force vector `F`, and trial displacement vector `V`. -/
noncomputable def potentialEnergy (K : Matrix (Fin d) (Fin d) ℝ) (F V : Fin d → ℝ) : ℝ :=
  (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V

/-- Definitional equality for `potentialEnergy`. -/
theorem potentialEnergy_def (K : Matrix (Fin d) (Fin d) ℝ) (F V : Fin d → ℝ) :
    potentialEnergy K F V = (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V := rfl

private lemma dotProduct_mulVec_symm_comm {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) (u v : Fin d → ℝ) :
    u ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ u) := by
  have hsymm : Kᵀ = K := Matrix.isHermitian_iff_isSymm.mp hK
  calc
    u ⬝ᵥ (K *ᵥ v) = (u ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec u K v
    _ = v ⬝ᵥ (u ᵥ* K) := dotProduct_comm _ _
    _ = v ⬝ᵥ (Kᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (K *ᵥ u) := by rw [hsymm]

/-- Quadratic expansion of the potential energy around an equilibrium solution `K *ᵥ U = F`. -/
theorem potentialEnergy_sub_eq_of_equilibrium {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) {F U : Fin d → ℝ} (hEq : K *ᵥ U = F) (V : Fin d → ℝ) :
    potentialEnergy K F V - potentialEnergy K F U =
      (1 / 2) * ((V - U) ⬝ᵥ (K *ᵥ (V - U))) := by
  have hVU : V ⬝ᵥ (K *ᵥ U) = U ⬝ᵥ (K *ᵥ V) := dotProduct_mulVec_symm_comm hK V U
  have hKU : V ⬝ᵥ F = V ⬝ᵥ (K *ᵥ U) := by rw [hEq]
  have hUU : U ⬝ᵥ F = U ⬝ᵥ (K *ᵥ U) := by rw [hEq]
  rw [potentialEnergy_def, potentialEnergy_def, dotProduct_comm F V, dotProduct_comm F U,
    hKU, hUU, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hVU]
  ring

/-- Unique solvability of the linear-elastic equilibrium equation `K *ᵥ U = F` for any symmetric
positive-definite stiffness matrix `K : Matrix (Fin d) (Fin d) ℝ`, with explicit solution
`U = K⁻¹ *ᵥ F`. -/
theorem existsUnique_equilibrium_of_posDef {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) (F : Fin d → ℝ) :
    ∃! U : Fin d → ℝ, K *ᵥ U = F := by
  have hunit : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  refine ⟨K⁻¹ *ᵥ F, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hunit, Matrix.one_mulVec]
  · intro U hU
    calc
      U = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ U := (Matrix.one_mulVec U).symm
      _ = (K⁻¹ * K) *ᵥ U := by rw [Matrix.nonsing_inv_mul K hunit]
      _ = K⁻¹ *ᵥ (K *ᵥ U) := (Matrix.mulVec_mulVec U K⁻¹ K).symm
      _ = K⁻¹ *ᵥ F := by rw [hU]

/-- Explicit equilibrium solution formula `U = K⁻¹ *ᵥ F` for a positive-definite stiffness matrix
`K`. -/
theorem equilibrium_eq_inv_mulVec {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {F U : Fin d → ℝ} (hEq : K *ᵥ U = F) :
    U = K⁻¹ *ᵥ F := by
  have hunit : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  calc
    U = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ U := (Matrix.one_mulVec U).symm
    _ = (K⁻¹ * K) *ᵥ U := by rw [Matrix.nonsing_inv_mul K hunit]
    _ = K⁻¹ *ᵥ (K *ᵥ U) := (Matrix.mulVec_mulVec U K⁻¹ K).symm
    _ = K⁻¹ *ᵥ F := by rw [hEq]

/-- Structural compliance equals the elastic strain-energy quadratic form `U ⬝ᵥ (K *ᵥ U)` at
equilibrium `K *ᵥ U = F`. -/
theorem compliance_eq_quadForm {K : Matrix (Fin d) (Fin d) ℝ} {F U : Fin d → ℝ}
    (hEq : K *ᵥ U = F) :
    F ⬝ᵥ U = U ⬝ᵥ (K *ᵥ U) := by
  rw [← hEq, dotProduct_comm]

/-- Nonnegativity of structural compliance `F ⬝ᵥ U` for a positive-definite stiffness matrix `K`
at equilibrium `K *ᵥ U = F`. -/
theorem compliance_nonneg_of_posDef {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {F U : Fin d → ℝ} (hEq : K *ᵥ U = F) :
    0 ≤ F ⬝ᵥ U := by
  rw [compliance_eq_quadForm hEq]
  simpa using hK.posSemidef.dotProduct_mulVec_nonneg U

/-- Strict positivity of structural compliance `F ⬝ᵥ U` for a positive-definite stiffness matrix `K`
and nonzero external force `F ≠ 0` at equilibrium `K *ᵥ U = F`. -/
theorem compliance_pos_of_posDef {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) {F U : Fin d → ℝ} (hEq : K *ᵥ U = F) (hF : F ≠ 0) :
    0 < F ⬝ᵥ U := by
  have hU : U ≠ 0 := by
    intro h0
    apply hF
    rw [← hEq, h0, Matrix.mulVec_zero]
  rw [compliance_eq_quadForm hEq]
  simpa using hK.dotProduct_mulVec_pos hU

/-- **Principle of minimum potential energy**: for a symmetric positive-definite stiffness matrix
`K : Matrix (Fin d) (Fin d) ℝ` and external load `F`, a displacement vector `U` satisfies the
equilibrium equation `K *ᵥ U = F` if and only if `U` minimizes the total potential energy
`V ↦ (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V` over `Set.univ`. -/
theorem equilibrium_iff_isMinOn_potentialEnergy {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) (F U : Fin d → ℝ) :
    K *ᵥ U = F ↔
      IsMinOn (fun V ↦ (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V) Set.univ U := by
  constructor
  · intro hEq V _
    change potentialEnergy K F U ≤ potentialEnergy K F V
    have hdiff := potentialEnergy_sub_eq_of_equilibrium hK.isHermitian hEq V
    have hnonneg : 0 ≤ (V - U) ⬝ᵥ (K *ᵥ (V - U)) := by
      simpa using hK.posSemidef.dotProduct_mulVec_nonneg (V - U)
    linarith
  · intro hmin
    have hvar : ∀ (W : Fin d → ℝ) (t : ℝ),
        0 ≤ (1 / 2) * t ^ 2 * (W ⬝ᵥ (K *ᵥ W)) + t * (W ⬝ᵥ (K *ᵥ U - F)) := by
      intro W t
      have hle : (1 / 2) * (U ⬝ᵥ (K *ᵥ U)) - F ⬝ᵥ U ≤
          (1 / 2) * ((U + t • W) ⬝ᵥ (K *ᵥ (U + t • W))) - F ⬝ᵥ (U + t • W) :=
        hmin (Set.mem_univ (U + t • W))
      have hsymm := dotProduct_mulVec_symm_comm hK.isHermitian U W
      have hexp :
          ((1 / 2) * ((U + t • W) ⬝ᵥ (K *ᵥ (U + t • W))) - F ⬝ᵥ (U + t • W)) -
            ((1 / 2) * (U ⬝ᵥ (K *ᵥ U)) - F ⬝ᵥ U) =
          (1 / 2) * t ^ 2 * (W ⬝ᵥ (K *ᵥ W)) + t * (W ⬝ᵥ (K *ᵥ U - F)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, smul_dotProduct, dotProduct_sub, hsymm, dotProduct_comm F W]
        simp only [smul_eq_mul]
        ring
      linarith
    set R : Fin d → ℝ := K *ᵥ U - F
    have hRzero : R = 0 := by
      by_contra hRne
      have hRKR : 0 < R ⬝ᵥ (K *ᵥ R) := by simpa using hK.dotProduct_mulVec_pos hRne
      have hRR : 0 < R ⬝ᵥ R := by
        have hsum : 0 < ∑ i : Fin d, R i * R i := by
          obtain ⟨i₀, hi₀⟩ : ∃ i, R i ≠ 0 := Function.ne_iff.mp hRne
          exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (R i))
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        exact hsum
      let t : ℝ := -(R ⬝ᵥ R) / (R ⬝ᵥ (K *ᵥ R))
      have hquad := hvar R t
      have hval : (1 / 2) * t ^ 2 * (R ⬝ᵥ (K *ᵥ R)) + t * (R ⬝ᵥ R) =
          -(R ⬝ᵥ R) ^ 2 / (2 * (R ⬝ᵥ (K *ᵥ R))) := by
        dsimp only [t]
        field_simp [hRKR.ne']
        ring
      rw [hval] at hquad
      have hneg : -(R ⬝ᵥ R) ^ 2 / (2 * (R ⬝ᵥ (K *ᵥ R))) < 0 := by
        have hnum : 0 < (R ⬝ᵥ R) ^ 2 := sq_pos_of_pos hRR
        have hden : 0 < 2 * (R ⬝ᵥ (K *ᵥ R)) := by positivity
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
      linarith
    exact sub_eq_zero.mp hRzero

/-- Uniqueness of the potential-energy minimizer for a symmetric positive-definite stiffness
matrix `K`. -/
theorem isMinOn_potentialEnergy_unique {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosDef) (F : Fin d → ℝ) :
    ∃! U : Fin d → ℝ,
      IsMinOn (fun V ↦ (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V) Set.univ U := by
  obtain ⟨U, hU, huniq⟩ := existsUnique_equilibrium_of_posDef hK F
  refine ⟨U, (equilibrium_iff_isMinOn_potentialEnergy hK F U).mp hU, ?_⟩
  intro V hV
  exact huniq V ((equilibrium_iff_isMinOn_potentialEnergy hK F V).mpr hV)

/-- Feasibility predicate for the low-fidelity homogenization-based topology optimization problem:
a design-state pair `(X, U)` is feasible if it satisfies linear-elastic equilibrium
`K X *ᵥ U = F`, the global volume fraction bound `V X ≤ V₀`, and the box constraints
`Xmin i ≤ X i ≤ Xmax i` for every design variable index `i`. -/
def LowFidelityFeasible {m : ℕ}
    (K : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ) (F : Fin d → ℝ)
    (V : (Fin m → ℝ) → ℝ) (V₀ : ℝ) (Xmin Xmax : Fin m → ℝ)
    (X : Fin m → ℝ) (U : Fin d → ℝ) : Prop :=
  K X *ᵥ U = F ∧ V X ≤ V₀ ∧ (∀ i, Xmin i ≤ X i ∧ X i ≤ Xmax i)

/-- Definitional equality for `LowFidelityFeasible`. -/
theorem lowFidelityFeasible_def {m : ℕ}
    (K : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ) (F : Fin d → ℝ)
    (V : (Fin m → ℝ) → ℝ) (V₀ : ℝ) (Xmin Xmax : Fin m → ℝ)
    (X : Fin m → ℝ) (U : Fin d → ℝ) :
    LowFidelityFeasible K F V V₀ Xmin Xmax X U =
      (K X *ᵥ U = F ∧ V X ≤ V₀ ∧ (∀ i, Xmin i ≤ X i ∧ X i ≤ Xmax i)) := rfl

/-- Logical characterization of `LowFidelityFeasible`. -/
@[simp, grind =]
theorem lowFidelityFeasible_iff {m : ℕ}
    {K : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ} {F : Fin d → ℝ}
    {V : (Fin m → ℝ) → ℝ} {V₀ : ℝ} {Xmin Xmax : Fin m → ℝ}
    {X : Fin m → ℝ} {U : Fin d → ℝ} :
    LowFidelityFeasible K F V V₀ Xmin Xmax X U ↔
      K X *ᵥ U = F ∧ V X ≤ V₀ ∧ (∀ i, Xmin i ≤ X i ∧ X i ≤ Xmax i) := Iff.rfl

/-- For any design `X` satisfying the volume and box constraints whose stiffness matrix `K X` is
positive definite, there exists a unique nodal displacement `U` making `(X, U)` low-fidelity
feasible, and its compliance is nonnegative. -/
theorem existsUnique_lowFidelityFeasible_of_posDef {m : ℕ}
    {K : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ} {F : Fin d → ℝ}
    {V : (Fin m → ℝ) → ℝ} {V₀ : ℝ} {Xmin Xmax X : Fin m → ℝ}
    (hK : (K X).PosDef) (hV : V X ≤ V₀) (hBox : ∀ i, Xmin i ≤ X i ∧ X i ≤ Xmax i) :
    ∃! U : Fin d → ℝ, LowFidelityFeasible K F V V₀ Xmin Xmax X U := by
  obtain ⟨U, hEq, huniq⟩ := existsUnique_equilibrium_of_posDef hK F
  exact ⟨U, ⟨hEq, hV, hBox⟩, fun W hW ↦ huniq W hW.1⟩

end LowFidelityCompliance

/-! ### VAE reparameterization trick and closed-form Gaussian KL divergence -/

section VaeReparamAndKl

variable {N_lat : ℕ}

/-- VAE reparameterization map `z_lat = μ + σ ∘ ε` transforming standard Gaussian noise `ε` into a
latent sample with coordinatewise mean `μ i` and scale `σ i`. -/
def vaeReparam (μ σ ε : Fin N_lat → ℝ) : Fin N_lat → ℝ :=
  fun i ↦ μ i + σ i * ε i

/-- Definitional equality for `vaeReparam`. -/
theorem vaeReparam_def (μ σ ε : Fin N_lat → ℝ) :
    vaeReparam μ σ ε = fun i ↦ μ i + σ i * ε i := rfl

@[simp]
theorem vaeReparam_apply (μ σ ε : Fin N_lat → ℝ) (i : Fin N_lat) :
    vaeReparam μ σ ε i = μ i + σ i * ε i := rfl

private lemma gaussianReal_map_affine_std (m s : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ m + s * x) =
      gaussianReal m ⟨s ^ 2, sq_nonneg s⟩ := by
  have hcomp : (fun x : ℝ ↦ m + s * x) = (fun y : ℝ ↦ m + y) ∘ (fun x : ℝ ↦ s * x) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  rfl

/-- Exact pushforward law of the VAE reparameterization trick: pushing the standard multivariate
Gaussian `Measure.pi fun _ ↦ gaussianReal 0 1` forward along `vaeReparam μ σ` produces the
factorized diagonal Gaussian posterior `Measure.pi fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, _⟩`. -/
theorem map_vaeReparam_stdGaussian (μ σ : Fin N_lat → ℝ) :
    (Measure.pi fun _ : Fin N_lat ↦ gaussianReal 0 1).map (vaeReparam μ σ) =
      Measure.pi fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ := by
  have : ∀ i : Fin N_lat,
      SigmaFinite (gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩) := fun i ↦ by
    have : IsProbabilityMeasure (gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    infer_instance
  have hmp : MeasurePreserving (vaeReparam μ σ)
      (Measure.pi fun _ : Fin N_lat ↦ gaussianReal 0 1)
      (Measure.pi fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩) :=
    measurePreserving_pi (fun _ : Fin N_lat ↦ gaussianReal 0 1)
      (fun i ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)
      (f := fun i x ↦ μ i + σ i * x)
      (fun i ↦ ⟨by fun_prop, gaussianReal_map_affine_std (μ i) (σ i)⟩)
  exact hmp.map_eq

/-- Closed-form VAE Kullback–Leibler regularization loss between the diagonal Gaussian posterior
`∏ i, N(μ i, (σ i)²)` and the isotropic standard Gaussian prior `∏ i, N(0, 1)`:
`L_KL(μ, σ) = -(1 / 2) * ∑ i, (1 + log ((σ i) ^ 2) - (μ i) ^ 2 - (σ i) ^ 2)`. -/
noncomputable def vaeKlLoss (μ σ : Fin N_lat → ℝ) : ℝ :=
  -(1 / 2) * ∑ i : Fin N_lat, (1 + Real.log ((σ i) ^ 2) - (μ i) ^ 2 - (σ i) ^ 2)

/-- Definitional equality for `vaeKlLoss`. -/
theorem vaeKlLoss_def (μ σ : Fin N_lat → ℝ) :
    vaeKlLoss μ σ =
      -(1 / 2) * ∑ i : Fin N_lat, (1 + Real.log ((σ i) ^ 2) - (μ i) ^ 2 - (σ i) ^ 2) := rfl

private lemma vaeKl_term_eq (m s : ℝ) :
    Real.log ((1 : ℝ) / s ^ 2) + (s ^ 2 + (m - 0) ^ 2) / 1 - 1 =
      -(1 + Real.log (s ^ 2) - m ^ 2 - s ^ 2) := by
  rw [one_div, Real.log_inv, div_one, sub_zero]
  ring

private lemma vaeKl_sum_eq (μ σ : Fin N_lat → ℝ) :
    (2⁻¹ : ℝ) * ∑ i : Fin N_lat,
        (Real.log ((1 : ℝ) / (σ i) ^ 2) + ((σ i) ^ 2 + (μ i - 0) ^ 2) / 1 - 1) =
      vaeKlLoss μ σ := by
  rw [vaeKlLoss_def]
  have hterm : ∀ i : Fin N_lat,
      Real.log ((1 : ℝ) / (σ i) ^ 2) + ((σ i) ^ 2 + (μ i - 0) ^ 2) / 1 - 1 =
        -(1 + Real.log ((σ i) ^ 2) - (μ i) ^ 2 - (σ i) ^ 2) :=
    fun i ↦ vaeKl_term_eq (μ i) (σ i)
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

/-- Exact identification of `InformationTheory.klDiv` between the factorized Gaussian VAE posterior
and standard Gaussian prior with `ENNReal.ofReal (vaeKlLoss μ σ)` when every `σ i ≠ 0`. -/
theorem klDiv_vaePosterior_prior (μ σ : Fin N_lat → ℝ) (hσ : ∀ i, σ i ≠ 0) :
    InformationTheory.klDiv
        (Measure.pi fun i : Fin N_lat ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)
        (Measure.pi fun _ : Fin N_lat ↦ gaussianReal 0 1) =
      ENNReal.ofReal (vaeKlLoss μ σ) := by
  have hv₁ : ∀ i : Fin N_lat, (⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ : ℝ≥0) ≠ 0 := fun i ↦ by
    intro h
    have h' : (σ i) ^ 2 = 0 := congrArg Subtype.val h
    exact hσ i (sq_eq_zero_iff.mp h')
  have hv₂ : ∀ _ : Fin N_lat, (1 : ℝ≥0) ≠ 0 := fun _ ↦ one_ne_zero
  rw [InformationTheory.klDiv_pi_gaussianReal μ (fun _ ↦ 0) hv₁ hv₂]
  congr 1
  change (2⁻¹ : ℝ) * ∑ i : Fin N_lat,
      (Real.log ((1 : ℝ) / (σ i) ^ 2) + ((σ i) ^ 2 + (μ i - 0) ^ 2) / 1 - 1) =
    vaeKlLoss μ σ
  exact vaeKl_sum_eq μ σ

/-- Real-valued exact identification `(InformationTheory.klDiv ...).toReal = vaeKlLoss μ σ` when
every `σ i ≠ 0`. -/
theorem toReal_klDiv_vaePosterior_prior (μ σ : Fin N_lat → ℝ) (hσ : ∀ i, σ i ≠ 0) :
    (InformationTheory.klDiv
        (Measure.pi fun i : Fin N_lat ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)
        (Measure.pi fun _ : Fin N_lat ↦ gaussianReal 0 1)).toReal =
      vaeKlLoss μ σ := by
  have hv₁ : ∀ i : Fin N_lat, (⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ : ℝ≥0) ≠ 0 := fun i ↦ by
    intro h
    have h' : (σ i) ^ 2 = 0 := congrArg Subtype.val h
    exact hσ i (sq_eq_zero_iff.mp h')
  have hv₂ : ∀ _ : Fin N_lat, (1 : ℝ≥0) ≠ 0 := fun _ ↦ one_ne_zero
  rw [InformationTheory.toReal_klDiv_pi_gaussianReal μ (fun _ ↦ 0) hv₁ hv₂]
  change (2⁻¹ : ℝ) * ∑ i : Fin N_lat,
      (Real.log ((1 : ℝ) / (σ i) ^ 2) + ((σ i) ^ 2 + (μ i - 0) ^ 2) / 1 - 1) =
    vaeKlLoss μ σ
  exact vaeKl_sum_eq μ σ

private lemma vaeKl_coord_nonneg (m s : ℝ) (hs : s ≠ 0) :
    0 ≤ -(1 + Real.log (s ^ 2) - m ^ 2 - s ^ 2) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hlog : Real.log (s ^ 2) ≤ s ^ 2 - 1 := Real.log_le_sub_one_of_pos hs2
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  linarith

private lemma vaeKl_coord_eq_zero_iff (m s : ℝ) (hs : s ≠ 0) :
    -(1 + Real.log (s ^ 2) - m ^ 2 - s ^ 2) = 0 ↔ m = 0 ∧ s ^ 2 = 1 := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hlog : Real.log (s ^ 2) ≤ s ^ 2 - 1 := Real.log_le_sub_one_of_pos hs2
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  constructor
  · intro h
    have hm0 : m ^ 2 = 0 := by linarith
    have hlog_eq : Real.log (s ^ 2) = s ^ 2 - 1 := by linarith
    have hs1 : s ^ 2 = 1 := by
      by_contra hne
      have hstrict : Real.log (s ^ 2) < s ^ 2 - 1 := Real.log_lt_sub_one_of_pos hs2 hne
      linarith
    exact ⟨sq_eq_zero_iff.mp hm0, hs1⟩
  · rintro ⟨rfl, hs1⟩
    rw [hs1, Real.log_one]
    ring

/-- Nonnegativity of `vaeKlLoss μ σ` whenever every scale parameter `σ i` is nonzero. -/
theorem vaeKlLoss_nonneg {μ σ : Fin N_lat → ℝ} (hσ : ∀ i, σ i ≠ 0) :
    0 ≤ vaeKlLoss μ σ := by
  rw [← toReal_klDiv_vaePosterior_prior μ σ hσ]
  exact ENNReal.toReal_nonneg

/-- Exact zero-loss characterization for `vaeKlLoss`: for nonzero scale parameters `σ i ≠ 0`,
`vaeKlLoss μ σ = 0` if and only if every coordinate has zero mean `μ i = 0` and unit variance
`(σ i) ^ 2 = 1`. -/
theorem vaeKlLoss_eq_zero_iff {μ σ : Fin N_lat → ℝ} (hσ : ∀ i, σ i ≠ 0) :
    vaeKlLoss μ σ = 0 ↔ ∀ i, μ i = 0 ∧ (σ i) ^ 2 = 1 := by
  rw [vaeKlLoss_def]
  have hrewrite :
      -(1 / 2 : ℝ) * ∑ i : Fin N_lat, (1 + Real.log ((σ i) ^ 2) - (μ i) ^ 2 - (σ i) ^ 2) =
        (1 / 2 : ℝ) * ∑ i : Fin N_lat, (-(1 + Real.log ((σ i) ^ 2) - (μ i) ^ 2 - (σ i) ^ 2)) := by
    rw [Finset.sum_neg_distrib]
    ring
  rw [hrewrite, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ vaeKl_coord_nonneg (μ i) (σ i) (hσ i))]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i ↦ vaeKl_coord_eq_zero_iff (μ i) (σ i) (hσ i)

/-- Under positive standard deviations `∀ i, 0 < σ i`, `vaeKlLoss μ σ = 0` if and only if `μ = 0`
and `σ = 1`. -/
theorem vaeKlLoss_eq_zero_iff_of_pos {μ σ : Fin N_lat → ℝ} (hσ : ∀ i, 0 < σ i) :
    vaeKlLoss μ σ = 0 ↔ μ = 0 ∧ σ = 1 := by
  rw [vaeKlLoss_eq_zero_iff (fun i ↦ (hσ i).ne')]
  constructor
  · intro h
    refine ⟨funext fun i ↦ (h i).1, funext fun i ↦ ?_⟩
    have hsq : (σ i) ^ 2 = 1 := (h i).2
    have hpos : 0 < σ i := hσ i
    change σ i = 1
    nlinarith
  · rintro ⟨rfl, rfl⟩ i
    simp

/-- Weighted VAE training objective `L = L_recon + β * L_KL(μ, σ)`. -/
noncomputable def vaeTotalLoss (β recon : ℝ) (μ σ : Fin N_lat → ℝ) : ℝ :=
  recon + β * vaeKlLoss μ σ

/-- Definitional equality for `vaeTotalLoss`. -/
theorem vaeTotalLoss_def (β recon : ℝ) (μ σ : Fin N_lat → ℝ) :
    vaeTotalLoss β recon μ σ = recon + β * vaeKlLoss μ σ := rfl

/-- The reconstruction loss lower-bounds the weighted VAE loss whenever `0 ≤ β` and every
`σ i ≠ 0`. -/
theorem recon_le_vaeTotalLoss {β recon : ℝ} {μ σ : Fin N_lat → ℝ}
    (hβ : 0 ≤ β) (hσ : ∀ i, σ i ≠ 0) :
    recon ≤ vaeTotalLoss β recon μ σ := by
  rw [vaeTotalLoss_def]
  have hkl : 0 ≤ vaeKlLoss μ σ := vaeKlLoss_nonneg hσ
  nlinarith

/-- For strictly positive KL weight `0 < β` and nonzero `σ i`, the VAE total loss equals the
reconstruction loss if and only if the posterior matches the isotropic prior (`μ i = 0` and
`(σ i) ^ 2 = 1` for all `i`). -/
theorem vaeTotalLoss_eq_recon_iff {β recon : ℝ} {μ σ : Fin N_lat → ℝ}
    (hβ : 0 < β) (hσ : ∀ i, σ i ≠ 0) :
    vaeTotalLoss β recon μ σ = recon ↔ ∀ i, μ i = 0 ∧ (σ i) ^ 2 = 1 := by
  rw [vaeTotalLoss_def, add_eq_left, mul_eq_zero, or_iff_right hβ.ne',
    vaeKlLoss_eq_zero_iff hσ]

/-- Monotonicity of `vaeTotalLoss` with respect to the KL regularization weight `β`. -/
theorem vaeTotalLoss_mono_beta {β₁ β₂ recon : ℝ} {μ σ : Fin N_lat → ℝ}
    (hβ : β₁ ≤ β₂) (hσ : ∀ i, σ i ≠ 0) :
    vaeTotalLoss β₁ recon μ σ ≤ vaeTotalLoss β₂ recon μ σ := by
  rw [vaeTotalLoss_def, vaeTotalLoss_def]
  have hkl : 0 ≤ vaeKlLoss μ σ := vaeKlLoss_nonneg hσ
  nlinarith

end VaeReparamAndKl

/-! ### Non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete 3-candidate Pareto front witness: candidates `0` (objectives `(0.3, 4.0)`) and `1`
(objectives `(0.6, 2.0)`) form the non-dominated front, while candidate `2` (objectives
`(0.5, 4.5)`) is strictly dominated by candidate `0` and excluded from `nonDominatedFront`. -/
theorem nonDominatedFront_threeCandidate_witness :
    let G_vf : Fin 3 → ℝ := ![3 / 10, 6 / 10, 5 / 10]
    let G_opt : Fin 3 → ℝ := ![4, 2, 9 / 2]
    let front := nonDominatedFront Finset.univ (biObjective G_vf G_opt)
    (0 : Fin 3) ∈ front ∧ (1 : Fin 3) ∈ front ∧ (2 : Fin 3) ∉ front ∧
      G_vf 0 < G_vf 1 ∧ G_opt 1 < G_opt 0 := by
  intro G_vf G_opt front
  have h0 : (0 : Fin 3) ∈ front := by
    rw [mem_nonDominatedFront_iff]
    refine ⟨Finset.mem_univ _, fun w _ hdom ↦ ?_⟩
    obtain ⟨hle, ⟨i, hi⟩⟩ := hdom
    fin_cases w
    · fin_cases i <;> norm_num [biObjective, G_vf, G_opt] at hi
    · have := hle 0
      norm_num [biObjective, G_vf] at this
    · have := hle 0
      norm_num [biObjective, G_vf] at this
  have h1 : (1 : Fin 3) ∈ front := by
    rw [mem_nonDominatedFront_iff]
    refine ⟨Finset.mem_univ _, fun w _ hdom ↦ ?_⟩
    obtain ⟨hle, ⟨i, hi⟩⟩ := hdom
    fin_cases w
    · have := hle 1
      norm_num [biObjective, G_opt] at this
    · fin_cases i <;> norm_num [biObjective, G_vf, G_opt] at hi
    · have := hle 1
      norm_num [biObjective, G_opt] at this
  have h2 : (2 : Fin 3) ∉ front := by
    rw [mem_nonDominatedFront_iff]
    intro h
    apply h.2 0 (Finset.mem_univ 0)
    refine ⟨?_, ⟨0, by norm_num [biObjective, G_vf]⟩⟩
    intro i
    fin_cases i <;> norm_num [biObjective, G_vf, G_opt]
  have hvf : G_vf 0 < G_vf 1 := by norm_num [G_vf]
  have hopt : G_opt 1 < G_opt 0 := nonDominatedFront_strict_tradeoff h0 h1 hvf
  exact ⟨h0, h1, h2, hvf, hopt⟩

/-- Concrete `2 × 2` symmetric positive-definite linear-elastic equilibrium witness with
stiffness matrix `[[2, -1], [-1, 2]]`, external force `[1, 2]`, unique displacement `[4/3, 5/3]`,
and strictly positive compliance `14 / 3`. -/
theorem lowFidelity_twoByTwo_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then 2 else -1
    let F : Fin 2 → ℝ := ![1, 2]
    let U : Fin 2 → ℝ := ![4 / 3, 5 / 3]
    K.PosDef ∧ K *ᵥ U = F ∧ F ⬝ᵥ U = 14 / 3 ∧
      IsMinOn (fun V ↦ (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V) Set.univ U := by
  intro K F U
  have hHerm : K.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  have hPosDef : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (K *ᵥ x) = (x 0 - x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, mulVec, K, Matrix.of_apply, Fin.sum_univ_two, star_trivial]
      norm_num
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
  have hEq : K *ᵥ U = F := by
    ext i
    fin_cases i <;>
      simp [K, F, U, mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hComp : F ⬝ᵥ U = 14 / 3 := by
    simp only [F, U, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hMin : IsMinOn (fun V ↦ (1 / 2) * (V ⬝ᵥ (K *ᵥ V)) - F ⬝ᵥ V) Set.univ U :=
    (equilibrium_iff_isMinOn_potentialEnergy hPosDef F U).mp hEq
  exact ⟨hPosDef, hEq, hComp, hMin⟩

/-- Concrete `N_lat = 2` VAE KL divergence witness: for `μ = ![1, 0]` and `σ = ![1, 2]`, the
reparameterized posterior has strictly positive KL divergence `2 - Real.log 2` against the
isotropic standard Gaussian prior, matching `InformationTheory.klDiv`. -/
theorem vaeKlLoss_dimTwo_witness :
    let μ : Fin 2 → ℝ := ![1, 0]
    let σ : Fin 2 → ℝ := ![1, 2]
    vaeKlLoss μ σ = 2 - Real.log 2 ∧ 0 < vaeKlLoss μ σ ∧
      (InformationTheory.klDiv
        (Measure.pi fun i : Fin 2 ↦ gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).toReal = vaeKlLoss μ σ := by
  intro μ σ
  have hσ : ∀ i : Fin 2, σ i ≠ 0 := fun i ↦ by
    fin_cases i <;> norm_num [σ]
  have hval : vaeKlLoss μ σ = 2 - Real.log 2 := by
    rw [vaeKlLoss_def, Fin.sum_univ_two]
    simp only [μ, σ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog4 : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    rw [one_pow, Real.log_one, hlog4]
    ring
  have hpos : 0 < vaeKlLoss μ σ := by
    have hnn : 0 ≤ vaeKlLoss μ σ := vaeKlLoss_nonneg hσ
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hzero := (vaeKlLoss_eq_zero_iff hσ).mp h0.symm 0
    norm_num [μ] at hzero
  exact ⟨hval, hpos, toReal_klDiv_vaePosterior_prior μ σ hσ⟩

end NonVacuityWitnesses

end Papers.arxiv_2510_08830.EvolutionaryDehomogenization

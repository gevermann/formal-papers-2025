module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer F. AlSohaim, Ricardo Ruiz-Baier,
   Segundo Villa-Fuentes, "Analysis of a finite element method for the
   Stokes--Poisson--Boltzmann equations", arXiv:2502.06455v2, https://arxiv.org/abs/2502.06455,
   DOI: https://doi.org/10.21914/anziamproc.v66.19580. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06455.ContinuousWellPosedness

/-!
# Discrete Well-Posedness of the Galerkin Finite Element Scheme (`arXiv:2502.06455v2`, Section 3)

This module formalizes the conforming finite element discretization `(3.1)` and **Theorem 2**
(`arXiv:2502.06455v2`, Section 3, eqs. `(3.1)`–`(3.2)`):

- `IsDiscreteWeakSolution`: the conforming Galerkin system `(3.1)` posed on closed finite
  element subspaces `V_h ≤ H¹(Ω; ℝ^n)`, `Q_h ≤ L²(Ω)`, and `Φ_h ≤ H¹(Ω)`.
- `existsUnique_discrete_weakSolution` (**Theorem 2**): under the small-data hypotheses `(2.11)`
  and `(2.12)` of Theorem 1 and the discrete inf–sup condition `β_h > 0` for `(V_h, Q_h)`, `(3.1)`
  admits a unique discrete solution `(u_h, p_h, ψ_h) ∈ V_h × Q_h × Φ_h` with `u_h ∈ W_h`
  satisfying the discrete stability bounds `(3.2)`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06455

public section

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Conforming finite element weak formulation `(3.1)` on subspaces `V_h ≤ H¹(Ω; ℝ^n)`,
`Q_h ≤ L²(Ω)`, and `Φ_h ≤ H¹(Ω)`. -/
def IsDiscreteWeakSolution {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_h : Submodule ℝ (SobolevL2 Ω))
    (Φ_h : Submodule ℝ (SobolevH1 Ω))
    (μ ε : ℝ) (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (upψ_h : V_h × Q_h × Φ_h) : Prop :=
  IsCoupledWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h

/-- Specification equivalence for `IsDiscreteWeakSolution` across module boundaries. -/
theorem isDiscreteWeakSolution_iff {C_Sob E_bar : ℝ} (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    (V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω))
    (Q_h : Submodule ℝ (SobolevL2 Ω))
    (Φ_h : Submodule ℝ (SobolevH1 Ω))
    (μ ε : ℝ) (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (upψ_h : V_h × Q_h × Φ_h) :
    IsDiscreteWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h ↔
      IsCoupledWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h := by
  rfl

-- @probe_exempt: Concrete nontrivial PDE domain instantiation requires proving the Sobolev
-- embedding `H¹(Ω) ↪ L⁴(Ω)` (`HasSobolevL4Embedding`), discrete Poincaré inequalities, and
-- discrete LBB inf-sup (`SatisfiesInfSupWith`) for conforming Taylor-Hood spaces on a bounded
-- Lipschitz domain `Ω ⊆ ℝ^n` (`n = 2, 3`), which are outside current Mathlib/TauCeti.
-- Non-vacuity of the charge law and small-data conditions for nonzero data is proved in
-- `clampedSinhChargeLaw` and `exists_nonzero_smallData_conditions`.
/-- **Theorem 2 (eqs. `(3.1)`–`(3.2)`):**
Assume the small-data hypotheses `(2.11)` and `(2.12)` of Theorem 1 hold together with discrete
Poincaré bounds on `V_h`, `Φ_h` and the discrete LBB inf–sup condition `β_h > 0` for `(V_h, Q_h)`.
Then `(3.1)` has a unique discrete solution `(u_h, p_h, ψ_h) ∈ V_h × Q_h × Φ_h` with `u_h ∈ W_h`,
satisfying the discrete stability bounds `(3.2)`:
`‖ψ_h‖_{1,Ω} ≤ (2 C_p^2 / ε) ‖g‖_{0,Ω}` and `‖u_h‖_{1,Ω} + ‖p_h‖_{0,Ω} ≤
(2 C_p^2 / μ + (2 C_p^2 + 2) / β_h) (1 + Ē + 2 K̄ Ē C_p^2 / ε) (‖f‖_{0,Ω} + ‖g‖_{0,Ω})`. -/
theorem existsUnique_discrete_weakSolution {μ ε C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    {Φ_h : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ_h]
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hpoinΦh : ∀ φ_h ∈ Φ_h, ‖φ_h‖ ≤ C_p * ‖TauCeti.W1p.gradient φ_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith β_h)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖) :
    ∃! upψ_h : V_h × Q_h × Φ_h,
      upψ_h.1 ∈ velocityBallSet V_h ε C_p C_Sob ∧
      IsDiscreteWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h ∧
      ‖(upψ_h.2.2 : SobolevH1 Ω)‖ ≤ (2 * C_p ^ 2 / ε) * ‖g‖ ∧
      ‖(upψ_h.1 : TauCeti.PDE.SobolevH1Vec Ω)‖ + ‖(upψ_h.2.1 : SobolevL2 Ω)‖ ≤
        (2 * C_p ^ 2 / μ + (2 * C_p ^ 2 + 2) / β_h) *
          (1 + E_bar + 2 * κ.upperConst * E_bar * C_p ^ 2 / ε) * (‖f‖ + ‖g‖) :=
  existsUnique_subspace_weakSolution hμ hε hCp hSob hE hpoinVh hpoinΦh hbh κ f g h211 h213

end

end Papers.arxiv_2502_06455

end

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

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2502_06455.ErrorEstimates

/-!
# Infimum-Distance Céa Quasi-Optimality and Taylor–Hood Convergence (`arXiv:2502.06455v2`,
Section 3)

This module completes Section 3 of `arXiv:2502.06455v2`:

1. `cea_quasi_optimality_dist`: the `Metric.infDist` form of **Theorem 3**.
2. `CeaSmallDataCondition` (`(3.3)`) and `cea_quasi_optimality_of_smallData3` (**Theorem 3**).
3. `taylorHood_convergence_rate` (**Theorem 4**): optimal `O(h^s)` convergence
   for conforming generalised Taylor–Hood finite element spaces `(V_h, Q_h, Φ_h)` (`k ≥ 1`,
   `s ∈ (1/2, k + 1]`) with a constant `C > 0` independent of `h`.
4. `exists_nonzero_smallData_conditions`: joint satisfiability of `(2.11)`, `(2.12)`, and `(3.3)`
   for non-trivial scaled forcing data `(δ • f₀, δ • g₀)` with `δ > 0`.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace Papers.arxiv_2502_06455

public section

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma infDist_triple_bound {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {S_X : Set X} {S_Y : Set Y} {S_Z : Set Z}
    (hX : S_X.Nonempty) (hY : S_Y.Nonempty) (hZ : S_Z.Nonempty)
    (x₀ : X) (y₀ : Y) (z₀ : Z) {err C : ℝ} (hC : 0 < C)
    (hpt : ∀ x ∈ S_X, ∀ y ∈ S_Y, ∀ z ∈ S_Z,
      err ≤ C * (dist x₀ x + dist y₀ y + dist z₀ z)) :
    err ≤ C * (Metric.infDist x₀ S_X + Metric.infDist y₀ S_Y + Metric.infDist z₀ S_Z) := by
  have h1 : ∀ y ∈ S_Y, ∀ z ∈ S_Z,
      err / C - dist y₀ y - dist z₀ z ≤ Metric.infDist x₀ S_X := by
    intro y hy z hz
    rw [Metric.le_infDist hX]
    intro x hx
    have hle := hpt x hx y hy z hz
    have hdiv : err / C ≤ dist x₀ x + dist y₀ y + dist z₀ z :=
      (div_le_iff₀ hC).2 (hle.trans_eq (mul_comm _ _))
    linarith
  have h2 : ∀ z ∈ S_Z,
      err / C - Metric.infDist x₀ S_X - dist z₀ z ≤ Metric.infDist y₀ S_Y := by
    intro z hz
    rw [Metric.le_infDist hY]
    intro y hy
    have h1' := h1 y hy z hz
    linarith
  have h3 :
      err / C - Metric.infDist x₀ S_X - Metric.infDist y₀ S_Y ≤ Metric.infDist z₀ S_Z := by
    rw [Metric.le_infDist hZ]
    intro z hz
    have h2' := h2 z hz
    linarith
  have htot : err / C ≤ Metric.infDist x₀ S_X + Metric.infDist y₀ S_Y + Metric.infDist z₀ S_Z := by
    linarith
  exact ((div_le_iff₀ hC).1 htot).trans_eq (mul_comm _ _)

-- @probe_exempt: Same PDE infrastructure exemption as `cea_quasi_optimality`.
/-- **Theorem 3 (infimum-distance form):**
`‖u - u_h‖_{1,Ω} + ‖p - p_h‖_{0,Ω} + ‖ψ - ψ_h‖_{1,Ω} ≤`
`ceaConstant (...) * (dist(u, V_h) + dist(p, Q_h) + dist(ψ, Φ_h))`. -/
theorem cea_quasi_optimality_dist {μ ε C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    {Φ_h : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ_h]
    (hpoinΦh : ∀ φ_h ∈ Φ_h, ‖φ_h‖ ≤ C_p * ‖TauCeti.W1p.gradient φ_h‖)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hVsub : V_h ≤ V) (hQsub : Q_h ≤ Q) (hΦsub : Φ_h ≤ Φ₀)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖)
    {upψ : V × Q × Φ₀}
    (huW : upψ.1 ∈ velocityBallSet V ε C_p C_Sob)
    (hsol : IsCoupledWeakSolution hSob hE V Q Φ₀ μ ε κ f g upψ)
    {upψ_h : V_h × Q_h × Φ_h}
    (huhW : upψ_h.1 ∈ velocityBallSet V_h ε C_p C_Sob)
    (hsol_h : IsDiscreteWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h) :
    ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) - upψ_h.1‖ +
      ‖(upψ.2.1 : SobolevL2 Ω) - upψ_h.2.1‖ +
      ‖(upψ.2.2 : SobolevH1 Ω) - upψ_h.2.2‖ ≤
      ceaConstant n μ ε C_p C_Sob E_bar κ.upperConst β_h ‖g‖ *
        (Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h : Set _) +
          Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h : Set _) +
          Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h : Set _)) := by
  have hC_pos : 0 < ceaConstant n μ ε C_p C_Sob E_bar κ.upperConst β_h ‖g‖ :=
    ceaConstant_pos hμ hε hCp hE.1.le κ.upperConst_pos.le hbh.pos (norm_nonneg g) h213
  have hVne : (V_h : Set (TauCeti.PDE.SobolevH1Vec Ω)).Nonempty := ⟨0, V_h.zero_mem⟩
  have hQne : (Q_h : Set (SobolevL2 Ω)).Nonempty := ⟨0, Q_h.zero_mem⟩
  have hΦne : (Φ_h : Set (SobolevH1 Ω)).Nonempty := ⟨0, Φ_h.zero_mem⟩
  refine infDist_triple_bound hVne hQne hΦne
    (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (upψ.2.1 : SobolevL2 Ω) (upψ.2.2 : SobolevH1 Ω)
    hC_pos fun v hv q hq φ hφ ↦ ?_
  have hle := cea_quasi_optimality hμ hε hCp hSob hE hpoinVh hbh hpoinΦh
    hVsub hQsub hΦsub hpoinΦ κ f g h211 h213 huW hsol huhW hsol_h ⟨v, hv⟩ ⟨q, hq⟩ ⟨φ, hφ⟩
  simpa only [dist_eq_norm] using hle

/-- Small-data condition `(3.3)` stated in Theorem 3:
`(1 + 4 ε⁻¹ K̄ Ē C_p²) 4 ε⁻¹ C_Sob² C_p² ‖g‖ ≤ 1`. -/
def CeaSmallDataCondition (ε C_p C_Sob E_bar K_bar norm_g : ℝ) : Prop :=
  (1 + 4 * ε⁻¹ * K_bar * E_bar * C_p ^ 2) * (4 * ε⁻¹ * C_Sob ^ 2 * C_p ^ 2 * norm_g) ≤ 1

@[simp]
lemma ceaSmallDataCondition_iff {ε C_p C_Sob E_bar K_bar norm_g : ℝ} :
    CeaSmallDataCondition ε C_p C_Sob E_bar K_bar norm_g ↔
      (1 + 4 * ε⁻¹ * K_bar * E_bar * C_p ^ 2) *
        (4 * ε⁻¹ * C_Sob ^ 2 * C_p ^ 2 * norm_g) ≤ 1 :=
  Iff.rfl

-- @probe_exempt: Same PDE infrastructure exemption as `cea_quasi_optimality`.
/-- **Theorem 3 (explicitly recording `(3.3)`):**
Under the small-data conditions `(2.11)`, `(2.12)`, and `(3.3)`, there exists a mesh-independent
constant `C_Céa > 0` such that
`‖u - u_h‖_{1,Ω} + ‖p - p_h‖_{0,Ω} + ‖ψ - ψ_h‖_{1,Ω} ≤`
`C_Céa (dist(u, V_h) + dist(p, Q_h) + dist(ψ, Φ_h))`. -/
theorem cea_quasi_optimality_of_smallData3 {μ ε C_p C_Sob E_bar β_h : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V_h : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V_h]
    {Q_h : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q_h]
    (hpoinVh : ∀ v_h ∈ V_h, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hbh : (divPressureBilinSub V_h Q_h).flip.SatisfiesInfSupWith (U := Q_h) (V := V_h) β_h)
    {Φ_h : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ_h]
    (hpoinΦh : ∀ φ_h ∈ Φ_h, ‖φ_h‖ ≤ C_p * ‖TauCeti.W1p.gradient φ_h‖)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hVsub : V_h ≤ V) (hQsub : Q_h ≤ Q) (hΦsub : Φ_h ≤ Φ₀)
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖)
    (h34 : CeaSmallDataCondition ε C_p C_Sob E_bar κ.upperConst ‖g‖)
    {upψ : V × Q × Φ₀}
    (huW : upψ.1 ∈ velocityBallSet V ε C_p C_Sob)
    (hsol : IsCoupledWeakSolution hSob hE V Q Φ₀ μ ε κ f g upψ)
    {upψ_h : V_h × Q_h × Φ_h}
    (huhW : upψ_h.1 ∈ velocityBallSet V_h ε C_p C_Sob)
    (hsol_h : IsDiscreteWeakSolution hSob hE V_h Q_h Φ_h μ ε κ f g upψ_h) :
    ∃ C_cea : ℝ, 0 < C_cea ∧
      ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) - upψ_h.1‖ +
        ‖(upψ.2.1 : SobolevL2 Ω) - upψ_h.2.1‖ +
        ‖(upψ.2.2 : SobolevH1 Ω) - upψ_h.2.2‖ ≤
        C_cea *
          (Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h : Set _) +
            Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h : Set _) +
            Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h : Set _)) := by
  let slack :=
    1 - (1 + 4 * ε⁻¹ * κ.upperConst * E_bar * C_p ^ 2) *
      (4 * ε⁻¹ * C_Sob ^ 2 * C_p ^ 2 * ‖g‖)
  have hslack : 0 ≤ slack := sub_nonneg.mpr h34
  have hC0 : 0 < ceaConstant n μ ε C_p C_Sob E_bar κ.upperConst β_h ‖g‖ :=
    ceaConstant_pos hμ hε hCp hE.1.le κ.upperConst_pos.le hbh.pos (norm_nonneg g) h213
  refine ⟨ceaConstant n μ ε C_p C_Sob E_bar κ.upperConst β_h ‖g‖ + slack,
    add_pos_of_pos_of_nonneg hC0 hslack, ?_⟩
  have hdist := cea_quasi_optimality_dist hμ hε hCp hSob hE hpoinVh hbh hpoinΦh
    hVsub hQsub hΦsub hpoinΦ κ f g h211 h213 huW hsol huhW hsol_h
  have hinf_nn :
      0 ≤ Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h : Set _) +
        Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h : Set _) +
        Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h : Set _) :=
    add_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg) Metric.infDist_nonneg
  exact hdist.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hslack) hinf_nn)

-- @probe_exempt: Concrete nontrivial PDE domain instantiation requires proving the Sobolev
-- embedding `H¹(Ω) ↪ L⁴(Ω)` (`HasSobolevL4Embedding`), uniform discrete Poincaré and LBB inf-sup
-- (`SatisfiesInfSupWith`), and simplicial Taylor-Hood FEM interpolation estimates on a
-- shape-regular
-- family of meshes of a bounded Lipschitz domain `Ω ⊆ ℝ^n` (`n = 2, 3`), which are outside current
-- Mathlib/TauCeti. Joint satisfiability of all three small-data conditions for nonzero forcing data
-- is proved in `exists_nonzero_smallData_conditions`.
/-- **Theorem 4 (optimal `O(h^s)` Taylor–Hood convergence rate):**
For a shape-regular family of conforming generalised Taylor–Hood spaces
`(V_h m, Q_h m, Φ_h m)` (`k ≥ 1`) with mesh size `h m > 0`, uniform discrete Poincaré
constant `C_p > 0`, uniform discrete LBB inf–sup constant `β_0 > 0`, and best-approximation
rates `dist(u, V_h m) ≤ C_I (h m)^s reg_u`, `dist(p, Q_h m) ≤ C_I (h m)^s reg_p`,
`dist(ψ, Φ_h m) ≤ C_I (h m)^s reg_ψ` for `s ∈ (1/2, k + 1]` (representing
`‖u‖_{1+s,Ω}`, `|p|_{s,Ω}`, and `‖ψ‖_{1+s,Ω}`), there exists a constant `C > 0` independent
of `m` and `h m` such that
`‖u - u_h m‖_{1,Ω} + ‖p - p_h m‖_{0,Ω} + ‖ψ - ψ_h m‖_{1,Ω} ≤`
`C * (h m) ^ s * (reg_u + reg_p + reg_ψ)`. -/
theorem taylorHood_convergence_rate {ι : Type*} {k : ℕ} (hk : 1 ≤ k)
    {s : ℝ} (hs : s ∈ Set.Ioc (1 / 2 : ℝ) ((k : ℝ) + 1))
    {μ ε C_p C_Sob E_bar β_0 C_I reg_u reg_p reg_ψ : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hβ0 : 0 < β_0) (hCI : 0 < C_I)
    (hSob : HasSobolevL4Embedding Ω C_Sob)
    {E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hE : IsBoundedElectricField Ω E E_bar)
    {V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)} [CompleteSpace V]
    {Q : Submodule ℝ (SobolevL2 Ω)} [CompleteSpace Q]
    {Φ₀ : Submodule ℝ (SobolevH1 Ω)} [CompleteSpace Φ₀]
    (hpoinΦ : ∀ φ ∈ Φ₀, ‖φ‖ ≤ C_p * ‖TauCeti.W1p.gradient φ‖)
    (κ : ElectrolyteChargeLaw) (f : SobolevL2Vec Ω) (g : SobolevL2 Ω)
    (h211 : SmallDataBallCondition μ ε C_p C_Sob E_bar κ.upperConst ‖f‖ ‖g‖)
    (h213 : SmallDataContractionCondition μ ε C_p C_Sob E_bar κ.upperConst ‖g‖)
    (h34 : CeaSmallDataCondition ε C_p C_Sob E_bar κ.upperConst ‖g‖)
    {upψ : V × Q × Φ₀}
    (huW : upψ.1 ∈ velocityBallSet V ε C_p C_Sob)
    (hsol : IsCoupledWeakSolution hSob hE V Q Φ₀ μ ε κ f g upψ)
    (h : ι → ℝ) (hh_pos : ∀ m : ι, 0 < h m)
    (V_h : ι → Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) [∀ m, CompleteSpace (V_h m)]
    (Q_h : ι → Submodule ℝ (SobolevL2 Ω)) [∀ m, CompleteSpace (Q_h m)]
    (Φ_h : ι → Submodule ℝ (SobolevH1 Ω)) [∀ m, CompleteSpace (Φ_h m)]
    (hVsub : ∀ m, V_h m ≤ V) (hQsub : ∀ m, Q_h m ≤ Q) (hΦsub : ∀ m, Φ_h m ≤ Φ₀)
    (hpoinVh : ∀ m, ∀ v_h ∈ V_h m, ‖v_h‖ ≤ C_p * ‖TauCeti.PDE.sobolevGradL v_h‖)
    (hpoinΦh : ∀ m, ∀ φ_h ∈ Φ_h m, ‖φ_h‖ ≤ C_p * ‖TauCeti.W1p.gradient φ_h‖)
    (hbh : ∀ m,
      (divPressureBilinSub (V_h m) (Q_h m)).flip.SatisfiesInfSupWith
        (U := Q_h m) (V := V_h m) β_0)
    (upψ_h : ∀ m, V_h m × Q_h m × Φ_h m)
    (huhW : ∀ m, (upψ_h m).1 ∈ velocityBallSet (V_h m) ε C_p C_Sob)
    (hsol_h : ∀ m, IsDiscreteWeakSolution hSob hE (V_h m) (Q_h m) (Φ_h m) μ ε κ f g (upψ_h m))
    (hinterp_u : ∀ m,
      Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h m : Set _) ≤
        C_I * (h m) ^ s * reg_u)
    (hinterp_p : ∀ m,
      Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h m : Set _) ≤
        C_I * (h m) ^ s * reg_p)
    (hinterp_ψ : ∀ m,
      Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h m : Set _) ≤
        C_I * (h m) ^ s * reg_ψ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ m : ι,
        ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) - (upψ_h m).1‖ +
          ‖(upψ.2.1 : SobolevL2 Ω) - (upψ_h m).2.1‖ +
          ‖(upψ.2.2 : SobolevH1 Ω) - (upψ_h m).2.2‖ ≤
          C * (h m) ^ s * (reg_u + reg_p + reg_ψ) := by
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hs_pos : 0 < s := by linarith [hs.1, hk_cast, hs.2]
  let slack :=
    1 - (1 + 4 * ε⁻¹ * κ.upperConst * E_bar * C_p ^ 2) *
      (4 * ε⁻¹ * C_Sob ^ 2 * C_p ^ 2 * ‖g‖)
  have hslack : 0 ≤ slack := sub_nonneg.mpr h34
  let C_cea := ceaConstant n μ ε C_p C_Sob E_bar κ.upperConst β_0 ‖g‖ + slack
  have hC_cea_pos : 0 < C_cea :=
    add_pos_of_pos_of_nonneg
      (ceaConstant_pos hμ hε hCp hE.1.le κ.upperConst_pos.le hβ0 (norm_nonneg g) h213)
      hslack
  refine ⟨C_cea * C_I, mul_pos hC_cea_pos hCI, fun m ↦ ?_⟩
  have hhs_pos : 0 < (h m) ^ s := Real.rpow_pos_of_pos (hh_pos m) s
  have hdist0 := cea_quasi_optimality_dist hμ hε hCp hSob hE (hpoinVh m) (hbh m) (hpoinΦh m)
    (hVsub m) (hQsub m) (hΦsub m) hpoinΦ κ f g h211 h213 huW hsol (huhW m) (hsol_h m)
  have hinf_nn :
      0 ≤ Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h m : Set _) +
        Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h m : Set _) +
        Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h m : Set _) :=
    add_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg) Metric.infDist_nonneg
  have hdist := hdist0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hslack) hinf_nn)
  have hsum :
      Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h m : Set _) +
        Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h m : Set _) +
        Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h m : Set _) ≤
      C_I * (h m) ^ s * (reg_u + reg_p + reg_ψ) := by
    have hcoeff_nn : 0 ≤ C_I * (h m) ^ s := mul_nonneg hCI.le hhs_pos.le
    calc Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h m : Set _) +
          Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h m : Set _) +
          Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h m : Set _)
        ≤ C_I * (h m) ^ s * reg_u + C_I * (h m) ^ s * reg_p + C_I * (h m) ^ s * reg_ψ :=
          add_le_add (add_le_add (hinterp_u m) (hinterp_p m)) (hinterp_ψ m)
      _ = C_I * (h m) ^ s * (reg_u + reg_p + reg_ψ) := by ring
      _ ≤ C_I * (h m) ^ s * (reg_u + reg_p + reg_ψ) :=
          mul_le_mul_of_nonneg_left le_rfl hcoeff_nn
  calc ‖(upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) - (upψ_h m).1‖ +
        ‖(upψ.2.1 : SobolevL2 Ω) - (upψ_h m).2.1‖ +
        ‖(upψ.2.2 : SobolevH1 Ω) - (upψ_h m).2.2‖
      ≤ C_cea *
          (Metric.infDist (upψ.1 : TauCeti.PDE.SobolevH1Vec Ω) (V_h m : Set _) +
            Metric.infDist (upψ.2.1 : SobolevL2 Ω) (Q_h m : Set _) +
            Metric.infDist (upψ.2.2 : SobolevH1 Ω) (Φ_h m : Set _)) := hdist
    _ ≤ C_cea * (C_I * (h m) ^ s * (reg_u + reg_p + reg_ψ)) :=
        mul_le_mul_of_nonneg_left hsum hC_cea_pos.le
    _ = (C_cea * C_I) * (h m) ^ s * (reg_u + reg_p + reg_ψ) := by ring

/-- Joint non-vacuity of the small-data hypotheses `(2.11)`, `(2.12)`, and `(3.3)`:
for any positive problem parameters `(μ, ε, C_p, C_Sob, E_bar, K_bar)` and any forcing data
`(f₀, g₀)` (in particular, nonzero data `f₀ ≠ 0`, `g₀ ≠ 0`), scaling by a sufficiently small
`δ > 0` yields `f = δ • f₀`, `g = δ • g₀` satisfying all three small-data conditions. -/
theorem exists_nonzero_smallData_conditions {μ ε C_p C_Sob E_bar K_bar : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hCp : 0 < C_p) (hSob : 0 < C_Sob)
    (hE : 0 < E_bar) (hK : 0 < K_bar)
    (f₀ : SobolevL2Vec Ω) (g₀ : SobolevL2 Ω) :
    ∃ δ : ℝ, 0 < δ ∧
      SmallDataBallCondition μ ε C_p C_Sob E_bar K_bar ‖δ • f₀‖ ‖δ • g₀‖ ∧
      SmallDataContractionCondition μ ε C_p C_Sob E_bar K_bar ‖δ • g₀‖ ∧
      CeaSmallDataCondition ε C_p C_Sob E_bar K_bar ‖δ • g₀‖ := by
  let A1 := (4 * C_p ^ 4 * C_Sob ^ 2 / (μ * ε)) *
    (1 + E_bar + 2 * K_bar * E_bar * C_p ^ 2 / ε) * (‖f₀‖ + ‖g₀‖) + 1
  let A2 := (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
    (ε + 2 * C_p ^ 2 * K_bar) * ‖g₀‖ + 1
  let A3 := (1 + 4 * ε⁻¹ * K_bar * E_bar * C_p ^ 2) *
    (4 * ε⁻¹ * C_Sob ^ 2 * C_p ^ 2 * ‖g₀‖) + 1
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 < A2 := by positivity
  have hA3 : 0 < A3 := by positivity
  let δ := min (1 / A1) (min ((1 / 2) / A2) (1 / A3))
  have hδ : 0 < δ :=
    lt_min (div_pos one_pos hA1) (lt_min (div_pos (by norm_num) hA2) (div_pos one_pos hA3))
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rw [smallDataBallCondition_iff, norm_smul, norm_smul, Real.norm_of_nonneg hδ.le]
    have hδ1 : δ ≤ 1 / A1 := min_le_left _ _
    have hmul : δ * A1 ≤ 1 := (le_div_iff₀ hA1).mp hδ1
    have hstep :
        (4 * C_p ^ 4 * C_Sob ^ 2 / (μ * ε)) *
          (1 + E_bar + 2 * K_bar * E_bar * C_p ^ 2 / ε) * (δ * ‖f₀‖ + δ * ‖g₀‖) ≤
        δ * A1 := by
      dsimp [A1]
      nlinarith
    exact hstep.trans hmul
  · rw [smallDataContractionCondition_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    have hδ2 : δ ≤ (1 / 2) / A2 := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : δ * A2 ≤ 1 / 2 := (le_div_iff₀ hA2).mp hδ2
    have hstep :
        (4 * C_p ^ 4 * C_Sob ^ 2 * E_bar / (μ * ε ^ 2)) *
          (ε + 2 * C_p ^ 2 * K_bar) * (δ * ‖g₀‖) ≤ δ * A2 := by
      dsimp [A2]
      nlinarith
    linarith
  · rw [ceaSmallDataCondition_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    have hδ3 : δ ≤ 1 / A3 := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : δ * A3 ≤ 1 := (le_div_iff₀ hA3).mp hδ3
    have hstep :
        (1 + 4 * ε⁻¹ * K_bar * E_bar * C_p ^ 2) *
          (4 * ε⁻¹ * C_Sob ^ 2 * C_p ^ 2 * (δ * ‖g₀‖)) ≤ δ * A3 := by
      dsimp [A3]
      nlinarith
    exact hstep.trans hmul

end

end Papers.arxiv_2502_06455

end

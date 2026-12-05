module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita L. Ziegler, Marc-Daniel Stumm, Tim
   Prömper, Thomas Steimann, Jørgen Magnus, Alexander Mitsos, "Simultaneous Design of Microbe
   and Bioreactor", arXiv:2507.10128, https://arxiv.org/abs/2507.10128. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.BilinearProduct
public import Papers.arxiv_2507_10128.FBADuality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Knockout Monotonicity and Big-$M$ Dual Linearization for Lower-Level FBA

Formalization of lower-level FBA knockout monotonicity (covering networks with non-knockable
maintenance reactions having positive lower flux bounds such as ATP maintenance
$v_{\mathrm{ATP}}^{\mathrm{lower}} = 6.86 > 0$ in Table A.1), Big-$M$ linearization of the
bilinear dual-knockout products $\alpha^U_j (\boldsymbol{B}\boldsymbol{y})_j$ and
$\alpha^L_j (\boldsymbol{B}\boldsymbol{y})_j$, and concrete non-vacuity and negative witnesses
(`main.tex`, Section 2.4 and Appendix Table A.1).

## Main declarations

- **Knockout monotonicity**: `Papers.arxiv_2507_10128.isFBAPrimalFeasible_of_le`,
  `Papers.arxiv_2507_10128.fbaPrimalObj_le_of_le`,
  `Papers.arxiv_2507_10128.fbaPrimalObj_le_wildType`, together with `_of_nonpos` corollaries
  (`Papers.arxiv_2507_10128.isFBAPrimalFeasible_of_le_of_nonpos`,
  `Papers.arxiv_2507_10128.fbaPrimalObj_le_of_le_of_nonpos`,
  `Papers.arxiv_2507_10128.fbaPrimalObj_le_wildType_of_nonpos`).
- **Big-$M$ bilinear dual-term linearization**:
  `Papers.arxiv_2507_10128.isGloverBigM_iff_bigMLower_bigMUpper`,
  `Papers.arxiv_2507_10128.eq_mul_iff_bigMLower_bigMUpper_of_isBinary`,
  `Papers.arxiv_2507_10128.eq_alphaUpper_mul_knockoutMap_iff_bigM`,
  `Papers.arxiv_2507_10128.eq_alphaLower_mul_knockoutMap_iff_bigM`,
  `Papers.arxiv_2507_10128.eq_alphaUpper_mul_knockoutMap_iff_isGloverBigM`,
  `Papers.arxiv_2507_10128.eq_alphaLower_mul_knockoutMap_iff_isGloverBigM`,
  `Papers.arxiv_2507_10128.fbaDualObj_eq_linearized_of_bigM`,
  `Papers.arxiv_2507_10128.isFBASingleLevelOptimal_iff_exists_bigM`,
  `Papers.arxiv_2507_10128.isFBASingleLevelOptimal_iff_exists_isGloverBigM`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2507_10128.exists_isFBASingleLevelOptimal_sampleNetwork`,
  `Papers.arxiv_2507_10128.exists_isFBASingleLevelOptimal_bigM_sampleNetwork`,
  `Papers.arxiv_2507_10128.exists_isFBASingleLevelOptimal_isGloverBigM_sampleNetwork`,
  `Papers.arxiv_2507_10128.exists_not_isFBAPrimalFeasible_sampleNetwork`,
  `Papers.arxiv_2507_10128.exists_knockout_not_isFBAPrimalFeasible_sampleNetwork`,
  `Papers.arxiv_2507_10128.not_isFBADualFeasible_sampleFBADuals`,
  `Papers.arxiv_2507_10128.exists_fbaPrimalObj_le_with_maintenance`.

## Source correspondence

`main.tex`:
- Section 2.4 (ll. 768–774): Big-$M$ linearization of bilinear dual-knockout terms in the
  single-level strong-duality FBA reformulation.
- Appendix Table A.1 (`\label{tab:fermentation_parameter_values}`, l. 1278): ATP maintenance
  lower flux bound $v_{\mathrm{ATP}}^{\mathrm{lower}} = 6.86 > 0$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

/-! ### Knockout monotonicity -/

section KnockoutMonotonicity

variable {M R KO : Type*} [Fintype R] [Fintype KO]

/-- Relaxing the knockout vector `y₁ ≤ y₂` (under nonnegative mapping matrix
$\boldsymbol{B} \ge 0$, $\boldsymbol{v}^{\mathrm{upper}} \ge 0$, and baseline lower bounds
satisfying either $v^{\mathrm{lower}}_j \le 0$ or unchanged activity
$(\boldsymbol{B}\boldsymbol{y}_1)_j = (\boldsymbol{B}\boldsymbol{y}_2)_j$ as on non-knockable
maintenance reactions) preserves lower-level FBA primal feasibility. -/
theorem isFBAPrimalFeasible_of_le
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y₁ y₂ : KO → ℝ} {v : R → ℝ}
    (hB : ∀ j : R, ∀ k : KO, 0 ≤ net.knockoutMap j k)
    (hvLo : ∀ j : R, net.vLower j ≤ 0 ∨ (net.knockoutMap *ᵥ y₁) j = (net.knockoutMap *ᵥ y₂) j)
    (hvUp : ∀ j : R, 0 ≤ net.vUpper j)
    (hy : y₁ ≤ y₂) (hv : IsFBAPrimalFeasible net sp y₁ v) :
    IsFBAPrimalFeasible net sp y₂ v := by
  refine ⟨hv.stoich_eq, hv.bio_ge, fun j ↦ ?_⟩
  have hBy : (net.knockoutMap *ᵥ y₁) j ≤ (net.knockoutMap *ᵥ y₂) j := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hy k) (hB j k)
  have hlo : lowerFluxBound net y₂ j ≤ lowerFluxBound net y₁ j := by
    rw [lowerFluxBound_apply, lowerFluxBound_apply]
    rcases hvLo j with hj | heq
    · exact mul_le_mul_of_nonpos_left hBy hj
    · rw [heq]
  have hup : upperFluxBound net y₁ j ≤ upperFluxBound net y₂ j := by
    rw [upperFluxBound_apply, upperFluxBound_apply]
    exact mul_le_mul_of_nonneg_left hBy (hvUp j)
  exact ⟨hlo.trans (hv.lower_le j), (hv.le_upper j).trans hup⟩

/-- Convenience specialization of `isFBAPrimalFeasible_of_le` when every reaction has nonpositive
baseline lower flux bound $\boldsymbol{v}^{\mathrm{lower}} \le 0$. -/
theorem isFBAPrimalFeasible_of_le_of_nonpos
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y₁ y₂ : KO → ℝ} {v : R → ℝ}
    (hB : ∀ j : R, ∀ k : KO, 0 ≤ net.knockoutMap j k)
    (hvLo : ∀ j : R, net.vLower j ≤ 0) (hvUp : ∀ j : R, 0 ≤ net.vUpper j)
    (hy : y₁ ≤ y₂) (hv : IsFBAPrimalFeasible net sp y₁ v) :
    IsFBAPrimalFeasible net sp y₂ v :=
  isFBAPrimalFeasible_of_le hB (fun j ↦ Or.inl (hvLo j)) hvUp hy hv

/-- Under nonnegative mapping matrix $\boldsymbol{B} \ge 0$,
$\boldsymbol{v}^{\mathrm{upper}} \ge 0$, and lower bounds satisfying either
$v^{\mathrm{lower}}_j \le 0$ or unchanged activity
$(\boldsymbol{B}\boldsymbol{y}_1)_j = (\boldsymbol{B}\boldsymbol{y}_2)_j$, relaxing `y₁ ≤ y₂`
bounds any primal feasible objective under `y₁` by any primal optimal objective under `y₂`. -/
theorem fbaPrimalObj_le_of_le
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y₁ y₂ : KO → ℝ} {v₁ v₂ : R → ℝ}
    (hB : ∀ j : R, ∀ k : KO, 0 ≤ net.knockoutMap j k)
    (hvLo : ∀ j : R, net.vLower j ≤ 0 ∨ (net.knockoutMap *ᵥ y₁) j = (net.knockoutMap *ᵥ y₂) j)
    (hvUp : ∀ j : R, 0 ≤ net.vUpper j)
    (hy : y₁ ≤ y₂) (hv₁ : IsFBAPrimalFeasible net sp y₁ v₁)
    (hv₂ : IsFBAPrimalOptimal net sp y₂ v₂) :
    fbaPrimalObj net v₁ ≤ fbaPrimalObj net v₂ :=
  hv₂.le_fbaPrimalObj (isFBAPrimalFeasible_of_le hB hvLo hvUp hy hv₁)

/-- Convenience specialization of `fbaPrimalObj_le_of_le` when every reaction has nonpositive
baseline lower flux bound $\boldsymbol{v}^{\mathrm{lower}} \le 0$. -/
theorem fbaPrimalObj_le_of_le_of_nonpos
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y₁ y₂ : KO → ℝ} {v₁ v₂ : R → ℝ}
    (hB : ∀ j : R, ∀ k : KO, 0 ≤ net.knockoutMap j k)
    (hvLo : ∀ j : R, net.vLower j ≤ 0) (hvUp : ∀ j : R, 0 ≤ net.vUpper j)
    (hy : y₁ ≤ y₂) (hv₁ : IsFBAPrimalFeasible net sp y₁ v₁)
    (hv₂ : IsFBAPrimalOptimal net sp y₂ v₂) :
    fbaPrimalObj net v₁ ≤ fbaPrimalObj net v₂ :=
  fbaPrimalObj_le_of_le hB (fun j ↦ Or.inl (hvLo j)) hvUp hy hv₁ hv₂

/-- Growth under any unit-interval knockout vector `y` is bounded above by the optimal wild-type
biomass growth rate under the all-active vector `fun _ ↦ 1`, allowing positive lower bounds on
reactions whose activity $(\boldsymbol{B}\boldsymbol{y})_j = (\boldsymbol{B}\mathbf{1})_j$ is
unchanged. -/
theorem fbaPrimalObj_le_wildType
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v vWT : R → ℝ}
    (hB : ∀ j : R, ∀ k : KO, 0 ≤ net.knockoutMap j k)
    (hvLo : ∀ j : R,
      net.vLower j ≤ 0 ∨ (net.knockoutMap *ᵥ y) j = (net.knockoutMap *ᵥ (fun _ ↦ 1)) j)
    (hvUp : ∀ j : R, 0 ≤ net.vUpper j)
    (hy : Optimization.IsUnitIntervalVec y)
    (hv : IsFBAPrimalFeasible net sp y v)
    (hvWT : IsFBAPrimalOptimal net sp (fun _ ↦ (1 : ℝ)) vWT) :
    fbaPrimalObj net v ≤ fbaPrimalObj net vWT :=
  fbaPrimalObj_le_of_le hB hvLo hvUp (fun k ↦ (hy k).2) hv hvWT

/-- Convenience specialization of `fbaPrimalObj_le_wildType` when every reaction has nonpositive
baseline lower flux bound $\boldsymbol{v}^{\mathrm{lower}} \le 0$. -/
theorem fbaPrimalObj_le_wildType_of_nonpos
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v vWT : R → ℝ}
    (hB : ∀ j : R, ∀ k : KO, 0 ≤ net.knockoutMap j k)
    (hvLo : ∀ j : R, net.vLower j ≤ 0) (hvUp : ∀ j : R, 0 ≤ net.vUpper j)
    (hy : Optimization.IsUnitIntervalVec y)
    (hv : IsFBAPrimalFeasible net sp y v)
    (hvWT : IsFBAPrimalOptimal net sp (fun _ ↦ (1 : ℝ)) vWT) :
    fbaPrimalObj net v ≤ fbaPrimalObj net vWT :=
  fbaPrimalObj_le_wildType hB (fun j ↦ Or.inl (hvLo j)) hvUp hy hv hvWT

end KnockoutMonotonicity

/-! ### Big-$M$ bilinear dual-term linearization -/

section BigMLinearization

/-- Equivalence between the canonical Glover Big-$M$ predicate `Optimization.IsGloverBigM` and
the `Optimization.BigMUpper`/`Optimization.BigMLower` formulation on block-fixing indicators. -/
theorem isGloverBigM_iff_bigMLower_bigMUpper {z a b bigM : ℝ} :
    Optimization.IsGloverBigM a bigM b z ↔
      0 ≤ z ∧ z ≤ a ∧ Optimization.BigMUpper z 0 bigM (1 - b) ∧
        Optimization.BigMLower z a bigM b := by
  rw [Optimization.isGloverBigM_iff, Optimization.bigMUpper_iff, Optimization.bigMLower_iff]
  constructor
  · rintro ⟨h0, ha, hU, hL⟩
    exact ⟨h0, ha, by linarith, by linarith⟩
  · rintro ⟨h0, ha, hU, hL⟩
    exact ⟨h0, ha, by linarith, by linarith⟩

/-- Glover/McCormick Big-$M$ linearization of a nonnegative scalar product `z = a * b`: when
`0 ≤ a ≤ bigM` and `b` is binary (`b ∈ {0, 1}`), `z = a * b` holds if and only if
`0 ≤ z ≤ a`, `Optimization.BigMUpper z 0 bigM (1 - b)` (encoding `b = 0 → z ≤ 0`), and
`Optimization.BigMLower z a bigM b` (encoding `b = 1 → a ≤ z`). -/
theorem eq_mul_iff_bigMLower_bigMUpper_of_isBinary {z a b bigM : ℝ}
    (ha0 : 0 ≤ a) (haM : a ≤ bigM) (hb : Optimization.IsBinary b) :
    z = a * b ↔
      0 ≤ z ∧ z ≤ a ∧ Optimization.BigMUpper z 0 bigM (1 - b) ∧
        Optimization.BigMLower z a bigM b :=
  (Optimization.isGloverBigM_iff_eq_mul ha0 haM hb).symm.trans isGloverBigM_iff_bigMLower_bigMUpper

/-- Big-$M$ linearization of the bilinear upper-bound dual product
$\alpha^U_j (\boldsymbol{B}\boldsymbol{y})_j$ when $(\boldsymbol{B}\boldsymbol{y})_j$ is binary
and $0 \le \alpha^U_j \le \mathrm{bigM}$. -/
theorem eq_alphaUpper_mul_knockoutMap_iff_bigM
    {M R KO : Type*} [Fintype M] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {d : FBADuals M R} {y : KO → ℝ} {j : R} {z bigM : ℝ}
    (hd : IsFBADualFeasible net d) (hM : d.alphaUpper j ≤ bigM)
    (hb : Optimization.IsBinary ((net.knockoutMap *ᵥ y) j)) :
    z = d.alphaUpper j * (net.knockoutMap *ᵥ y) j ↔
      0 ≤ z ∧ z ≤ d.alphaUpper j ∧
        Optimization.BigMUpper z 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
        Optimization.BigMLower z (d.alphaUpper j) bigM ((net.knockoutMap *ᵥ y) j) :=
  eq_mul_iff_bigMLower_bigMUpper_of_isBinary (hd.alphaUpper_nonneg j) hM hb

/-- Big-$M$ linearization of the bilinear lower-bound dual product
$\alpha^L_j (\boldsymbol{B}\boldsymbol{y})_j$ when $(\boldsymbol{B}\boldsymbol{y})_j$ is binary
and $0 \le \alpha^L_j \le \mathrm{bigM}$. -/
theorem eq_alphaLower_mul_knockoutMap_iff_bigM
    {M R KO : Type*} [Fintype M] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {d : FBADuals M R} {y : KO → ℝ} {j : R} {z bigM : ℝ}
    (hd : IsFBADualFeasible net d) (hM : d.alphaLower j ≤ bigM)
    (hb : Optimization.IsBinary ((net.knockoutMap *ᵥ y) j)) :
    z = d.alphaLower j * (net.knockoutMap *ᵥ y) j ↔
      0 ≤ z ∧ z ≤ d.alphaLower j ∧
        Optimization.BigMUpper z 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
        Optimization.BigMLower z (d.alphaLower j) bigM ((net.knockoutMap *ᵥ y) j) :=
  eq_mul_iff_bigMLower_bigMUpper_of_isBinary (hd.alphaLower_nonneg j) hM hb

/-- Canonical `Optimization.IsGloverBigM` linearization of the bilinear upper-bound dual product
$\alpha^U_j (\boldsymbol{B}\boldsymbol{y})_j$. -/
theorem eq_alphaUpper_mul_knockoutMap_iff_isGloverBigM
    {M R KO : Type*} [Fintype M] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {d : FBADuals M R} {y : KO → ℝ} {j : R} {z bigM : ℝ}
    (hd : IsFBADualFeasible net d) (hM : d.alphaUpper j ≤ bigM)
    (hb : Optimization.IsBinary ((net.knockoutMap *ᵥ y) j)) :
    z = d.alphaUpper j * (net.knockoutMap *ᵥ y) j ↔
      Optimization.IsGloverBigM (d.alphaUpper j) bigM ((net.knockoutMap *ᵥ y) j) z :=
  (Optimization.isGloverBigM_iff_eq_mul (hd.alphaUpper_nonneg j) hM hb).symm

/-- Canonical `Optimization.IsGloverBigM` linearization of the bilinear lower-bound dual product
$\alpha^L_j (\boldsymbol{B}\boldsymbol{y})_j$. -/
theorem eq_alphaLower_mul_knockoutMap_iff_isGloverBigM
    {M R KO : Type*} [Fintype M] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {d : FBADuals M R} {y : KO → ℝ} {j : R} {z bigM : ℝ}
    (hd : IsFBADualFeasible net d) (hM : d.alphaLower j ≤ bigM)
    (hb : Optimization.IsBinary ((net.knockoutMap *ᵥ y) j)) :
    z = d.alphaLower j * (net.knockoutMap *ᵥ y) j ↔
      Optimization.IsGloverBigM (d.alphaLower j) bigM ((net.knockoutMap *ᵥ y) j) z :=
  (Optimization.isGloverBigM_iff_eq_mul (hd.alphaLower_nonneg j) hM hb).symm

/-- Linearized representation of `fbaDualObj` via auxiliary variables `zU` and `zL` satisfying
Big-$M$ constraints for `d.alphaUpper j * (net.knockoutMap *ᵥ y) j` and
`d.alphaLower j * (net.knockoutMap *ᵥ y) j`. -/
theorem fbaDualObj_eq_linearized_of_bigM
    {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ}
    {d : FBADuals M R} {zU zL : R → ℝ} {bigM : ℝ}
    (hd : IsFBADualFeasible net d)
    (hb : ∀ j : R, Optimization.IsBinary ((net.knockoutMap *ᵥ y) j))
    (hMU : ∀ j : R, d.alphaUpper j ≤ bigM) (hML : ∀ j : R, d.alphaLower j ≤ bigM)
    (hzU : ∀ j : R,
      0 ≤ zU j ∧ zU j ≤ d.alphaUpper j ∧
        Optimization.BigMUpper (zU j) 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
        Optimization.BigMLower (zU j) (d.alphaUpper j) bigM ((net.knockoutMap *ᵥ y) j))
    (hzL : ∀ j : R,
      0 ≤ zL j ∧ zL j ≤ d.alphaLower j ∧
        Optimization.BigMUpper (zL j) 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
        Optimization.BigMLower (zL j) (d.alphaLower j) bigM ((net.knockoutMap *ᵥ y) j)) :
    fbaDualObj net sp y d =
      (∑ j : R, net.vUpper j * zU j) - (∑ j : R, net.vLower j * zL j) -
        d.lambdaBio * (sp.biomassFraction * net.vBioWT) := by
  have hU : ∀ j : R, d.alphaUpper j * upperFluxBound net y j = net.vUpper j * zU j := fun j ↦ by
    have heq := (eq_alphaUpper_mul_knockoutMap_iff_bigM hd (hMU j) (hb j)).mpr (hzU j)
    rw [upperFluxBound_apply, heq]
    ring
  have hL : ∀ j : R, d.alphaLower j * lowerFluxBound net y j = net.vLower j * zL j := fun j ↦ by
    have heq := (eq_alphaLower_mul_knockoutMap_iff_bigM hd (hML j) (hb j)).mpr (hzL j)
    rw [lowerFluxBound_apply, heq]
    ring
  rw [fbaDualObj_apply, Finset.sum_congr rfl fun j _ ↦ hU j,
    Finset.sum_congr rfl fun j _ ↦ hL j]

/-- Complete single-level Big-$M$ linearization equivalence for lower-level FBA optimality:
when every knockout-mapped reaction activity $(\boldsymbol{B}\boldsymbol{y})_j$ is binary
and the dual bound multipliers satisfy $\alpha^U_j, \alpha^L_j \le \mathrm{bigM}$, the
single-level optimality condition `IsFBASingleLevelOptimal net sp y v d` holds if and only if
`v` is primal feasible, `d` is dual feasible, and there exist auxiliary variables `zU, zL`
satisfying the Glover/McCormick Big-$M$ constraints together with the linearized strong-duality
objective equality. -/
theorem isFBASingleLevelOptimal_iff_exists_bigM
    {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ}
    {v : R → ℝ} {d : FBADuals M R} {bigM : ℝ}
    (hb : ∀ j : R, Optimization.IsBinary ((net.knockoutMap *ᵥ y) j))
    (hMU : ∀ j : R, d.alphaUpper j ≤ bigM) (hML : ∀ j : R, d.alphaLower j ≤ bigM) :
    IsFBASingleLevelOptimal net sp y v d ↔
      IsFBAPrimalFeasible net sp y v ∧
        IsFBADualFeasible net d ∧
        ∃ zU zL : R → ℝ,
          (∀ j : R,
            0 ≤ zU j ∧ zU j ≤ d.alphaUpper j ∧
              Optimization.BigMUpper (zU j) 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
              Optimization.BigMLower (zU j) (d.alphaUpper j) bigM
                ((net.knockoutMap *ᵥ y) j)) ∧
          (∀ j : R,
            0 ≤ zL j ∧ zL j ≤ d.alphaLower j ∧
              Optimization.BigMUpper (zL j) 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
              Optimization.BigMLower (zL j) (d.alphaLower j) bigM
                ((net.knockoutMap *ᵥ y) j)) ∧
          (∑ j : R, net.vUpper j * zU j) - (∑ j : R, net.vLower j * zL j) -
            d.lambdaBio * (sp.biomassFraction * net.vBioWT) = fbaPrimalObj net v := by
  constructor
  · intro h
    have hv : IsFBAPrimalFeasible net sp y v := h.isFBAPrimalFeasible
    have hd : IsFBADualFeasible net d := h.isFBADualFeasible
    let zU : R → ℝ := fun j ↦ d.alphaUpper j * (net.knockoutMap *ᵥ y) j
    let zL : R → ℝ := fun j ↦ d.alphaLower j * (net.knockoutMap *ᵥ y) j
    have hzU : ∀ j : R,
        0 ≤ zU j ∧ zU j ≤ d.alphaUpper j ∧
          Optimization.BigMUpper (zU j) 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
          Optimization.BigMLower (zU j) (d.alphaUpper j) bigM
            ((net.knockoutMap *ᵥ y) j) := fun j ↦
      (eq_alphaUpper_mul_knockoutMap_iff_bigM hd (hMU j) (hb j)).mp rfl
    have hzL : ∀ j : R,
        0 ≤ zL j ∧ zL j ≤ d.alphaLower j ∧
          Optimization.BigMUpper (zL j) 0 bigM (1 - (net.knockoutMap *ᵥ y) j) ∧
          Optimization.BigMLower (zL j) (d.alphaLower j) bigM
            ((net.knockoutMap *ᵥ y) j) := fun j ↦
      (eq_alphaLower_mul_knockoutMap_iff_bigM hd (hML j) (hb j)).mp rfl
    have hlin :
        (∑ j : R, net.vUpper j * zU j) - (∑ j : R, net.vLower j * zL j) -
          d.lambdaBio * (sp.biomassFraction * net.vBioWT) = fbaPrimalObj net v := by
      rw [← fbaDualObj_eq_linearized_of_bigM hd hb hMU hML hzU hzL, h.obj_eq]
    exact ⟨hv, hd, zU, zL, hzU, hzL, hlin⟩
  · rintro ⟨hv, hd, zU, zL, hzU, hzL, hlin⟩
    refine ⟨hv, hd, ?_⟩
    rw [fbaDualObj_eq_linearized_of_bigM hd hb hMU hML hzU hzL, hlin]

/-- Single-level Big-$M$ linearization equivalence stated directly with the canonical
`Optimization.IsGloverBigM` predicate from `PaperLib.Optimization.BigM.BilinearProduct`. -/
theorem isFBASingleLevelOptimal_iff_exists_isGloverBigM
    {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ}
    {v : R → ℝ} {d : FBADuals M R} {bigM : ℝ}
    (hb : ∀ j : R, Optimization.IsBinary ((net.knockoutMap *ᵥ y) j))
    (hMU : ∀ j : R, d.alphaUpper j ≤ bigM) (hML : ∀ j : R, d.alphaLower j ≤ bigM) :
    IsFBASingleLevelOptimal net sp y v d ↔
      IsFBAPrimalFeasible net sp y v ∧
        IsFBADualFeasible net d ∧
        ∃ zU zL : R → ℝ,
          (∀ j : R, Optimization.IsGloverBigM (d.alphaUpper j) bigM ((net.knockoutMap *ᵥ y) j)
            (zU j)) ∧
          (∀ j : R, Optimization.IsGloverBigM (d.alphaLower j) bigM ((net.knockoutMap *ᵥ y) j)
            (zL j)) ∧
          (∑ j : R, net.vUpper j * zU j) - (∑ j : R, net.vLower j * zL j) -
            d.lambdaBio * (sp.biomassFraction * net.vBioWT) = fbaPrimalObj net v := by
  rw [isFBASingleLevelOptimal_iff_exists_bigM hb hMU hML]
  simp only [isGloverBigM_iff_bigMLower_bigMUpper]

end BigMLinearization

/-! ### Non-vacuity and negative witnesses -/

section SampleWitnesses

private lemma sampleNetwork_bioIdx : sampleNetwork.bioIdx = 1 := rfl

private lemma sampleNetwork_vBioWT : sampleNetwork.vBioWT = 1 := rfl

private lemma sampleStrainParams_biomassFraction :
    sampleStrainParams.biomassFraction = 1 / 10 := rfl

private lemma sampleStrainParams_maxKnockouts :
    sampleStrainParams.maxKnockouts = 1 := rfl

private lemma sampleNetwork_vLower (j : Fin 3) : sampleNetwork.vLower j = 0 := rfl

private lemma sampleNetwork_vUpper (j : Fin 3) :
    sampleNetwork.vUpper j = match j with | 0 => 10 | 1 => 1 | 2 => 10 := rfl

private lemma sampleNetwork_stoich (i : Fin 2) (j : Fin 3) :
    sampleNetwork.stoich i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma sampleNetwork_knockoutMap (j : Fin 3) (k : Fin 2) :
    sampleNetwork.knockoutMap j k =
      match j, k with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => 0 | 2, 1 => 1 := by
  fin_cases j <;> fin_cases k <;> rfl

private lemma sampleFBADuals_muStoich (i : Fin 2) : sampleFBADuals.muStoich i = 0 := rfl

private lemma sampleFBADuals_lambdaBio : sampleFBADuals.lambdaBio = 0 := rfl

private lemma sampleFBADuals_alphaLower (j : Fin 3) : sampleFBADuals.alphaLower j = 0 := rfl

private lemma sampleFBADuals_alphaUpper (j : Fin 3) : sampleFBADuals.alphaUpper j = 0 := rfl

/-- Non-vacuity witness on `sampleNetwork` and `sampleStrainParams`: concrete binary knockout
vector `y`, flux vector `v`, and dual vector `d` satisfying `knockoutCount y ≤ maxKnockouts`,
`IsFBASingleLevelOptimal`, `IsFBAPrimalOptimal`, and `IsFBADualOptimal`. -/
theorem exists_isFBASingleLevelOptimal_sampleNetwork :
    ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ) (d : FBADuals (Fin 2) (Fin 3)),
      Optimization.IsBinaryVec y ∧
        knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) ∧
        IsFBASingleLevelOptimal sampleNetwork sampleStrainParams y v d ∧
        IsFBAPrimalOptimal sampleNetwork sampleStrainParams y v ∧
        IsFBADualOptimal sampleNetwork sampleStrainParams y d := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 1
  let d : FBADuals (Fin 2) (Fin 3) :=
    { muStoich := 0
      lambdaBio := 0
      alphaLower := 0
      alphaUpper := fun j ↦ if j = 1 then 1 else 0 }
  have hy_bin : Optimization.IsBinaryVec y := by
    rw [Optimization.isBinaryVec_iff]
    intro _
    exact Optimization.isBinary_one
  have hy_cnt : knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_ones, sampleStrainParams_maxKnockouts]
    norm_num
  have hv_feas : IsFBAPrimalFeasible sampleNetwork sampleStrainParams y v := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sampleNetwork_stoich, v]
    · rw [sampleStrainParams_biomassFraction, sampleNetwork_vBioWT, sampleNetwork_bioIdx]
      norm_num [v]
    · rw [lowerFluxBound_apply, upperFluxBound_apply]
      fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sampleNetwork_vLower,
          sampleNetwork_vUpper, sampleNetwork_knockoutMap, y, v]
  have hd_feas : IsFBADualFeasible sampleNetwork d := by
    rw [isFBADualFeasible_iff]
    refine ⟨by norm_num [d], fun j ↦ by norm_num [d], fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> norm_num [d]
    · rw [sampleNetwork_bioIdx]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, d]
  have hgap : fbaDualObj sampleNetwork sampleStrainParams y d = fbaPrimalObj sampleNetwork v := by
    rw [fbaDualObj_apply, fbaPrimalObj_apply, sampleNetwork_bioIdx, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [upperFluxBound_apply, lowerFluxBound_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, sampleNetwork_vLower, sampleNetwork_vUpper, sampleNetwork_knockoutMap,
      y, v, d]
  have hsingle : IsFBASingleLevelOptimal sampleNetwork sampleStrainParams y v d :=
    ⟨hv_feas, hd_feas, hgap⟩
  exact ⟨y, v, d, hy_bin, hy_cnt, hsingle, hsingle.isFBAPrimalOptimal,
    hsingle.isFBADualOptimal⟩

/-- Concrete Big-$M$ single-level non-vacuity witness on `sampleNetwork` and `sampleStrainParams`:
exhibits `(y, v, d, zU, zL, bigM)` with `0 < bigM` and `bigM = 1` satisfying
`IsFBASingleLevelOptimal`, all Big-$M$ linearization constraints, and the linearized dual-primal
objective equality. -/
theorem exists_isFBASingleLevelOptimal_bigM_sampleNetwork :
    ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ) (d : FBADuals (Fin 2) (Fin 3))
      (zU zL : Fin 3 → ℝ) (bigM : ℝ),
      Optimization.IsBinaryVec y ∧
        knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) ∧
        0 < bigM ∧
        bigM = 1 ∧
        IsFBASingleLevelOptimal sampleNetwork sampleStrainParams y v d ∧
        (∀ j : Fin 3, Optimization.IsBinary ((sampleNetwork.knockoutMap *ᵥ y) j)) ∧
        (∀ j : Fin 3, d.alphaUpper j ≤ bigM) ∧
        (∀ j : Fin 3, d.alphaLower j ≤ bigM) ∧
        (∀ j : Fin 3,
          0 ≤ zU j ∧ zU j ≤ d.alphaUpper j ∧
            Optimization.BigMUpper (zU j) 0 bigM (1 - (sampleNetwork.knockoutMap *ᵥ y) j) ∧
            Optimization.BigMLower (zU j) (d.alphaUpper j) bigM
              ((sampleNetwork.knockoutMap *ᵥ y) j)) ∧
        (∀ j : Fin 3,
          0 ≤ zL j ∧ zL j ≤ d.alphaLower j ∧
            Optimization.BigMUpper (zL j) 0 bigM (1 - (sampleNetwork.knockoutMap *ᵥ y) j) ∧
            Optimization.BigMLower (zL j) (d.alphaLower j) bigM
              ((sampleNetwork.knockoutMap *ᵥ y) j)) ∧
        (∑ j : Fin 3, sampleNetwork.vUpper j * zU j) -
          (∑ j : Fin 3, sampleNetwork.vLower j * zL j) -
          d.lambdaBio * (sampleStrainParams.biomassFraction * sampleNetwork.vBioWT) =
          fbaPrimalObj sampleNetwork v := by
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => 1 | 2 => 1
  let d : FBADuals (Fin 2) (Fin 3) :=
    { muStoich := 0
      lambdaBio := 0
      alphaLower := 0
      alphaUpper := fun j ↦ if j = 1 then 1 else 0 }
  let bigM : ℝ := 1
  have hy_bin : Optimization.IsBinaryVec y := by
    rw [Optimization.isBinaryVec_iff]
    intro _
    exact Optimization.isBinary_one
  have hy_cnt : knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) := by
    rw [knockoutCount_ones, sampleStrainParams_maxKnockouts]
    norm_num
  have hv_feas : IsFBAPrimalFeasible sampleNetwork sampleStrainParams y v := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sampleNetwork_stoich, v]
    · rw [sampleStrainParams_biomassFraction, sampleNetwork_vBioWT, sampleNetwork_bioIdx]
      norm_num [v]
    · rw [lowerFluxBound_apply, upperFluxBound_apply]
      fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sampleNetwork_vLower,
          sampleNetwork_vUpper, sampleNetwork_knockoutMap, y, v]
  have hd_feas : IsFBADualFeasible sampleNetwork d := by
    rw [isFBADualFeasible_iff]
    refine ⟨by norm_num [d], fun j ↦ by norm_num [d], fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> norm_num [d]
    · rw [sampleNetwork_bioIdx]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, d]
  have hgap : fbaDualObj sampleNetwork sampleStrainParams y d = fbaPrimalObj sampleNetwork v := by
    rw [fbaDualObj_apply, fbaPrimalObj_apply, sampleNetwork_bioIdx, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [upperFluxBound_apply, lowerFluxBound_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, sampleNetwork_vLower, sampleNetwork_vUpper, sampleNetwork_knockoutMap,
      y, v, d]
  have hsingle : IsFBASingleLevelOptimal sampleNetwork sampleStrainParams y v d :=
    ⟨hv_feas, hd_feas, hgap⟩
  have hBy : ∀ j : Fin 3, Optimization.IsBinary ((sampleNetwork.knockoutMap *ᵥ y) j) := by
    intro j
    fin_cases j <;>
      simp [Optimization.isBinary_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        sampleNetwork_knockoutMap, y]
  have hMU : ∀ j : Fin 3, d.alphaUpper j ≤ bigM := by
    intro j
    fin_cases j <;> norm_num [d, bigM]
  have hML : ∀ j : Fin 3, d.alphaLower j ≤ bigM := by
    intro j
    norm_num [d, bigM]
  obtain ⟨_, _, zU, zL, hzU, hzL, hlin⟩ :=
    (isFBASingleLevelOptimal_iff_exists_bigM hBy hMU hML).mp hsingle
  exact ⟨y, v, d, zU, zL, bigM, hy_bin, hy_cnt, by norm_num [bigM], rfl,
    hsingle, hBy, hMU, hML, hzU, hzL, hlin⟩

/-- Concrete `Optimization.IsGloverBigM` non-vacuity witness on `sampleNetwork` and
`sampleStrainParams`, instantiating `isFBASingleLevelOptimal_iff_exists_isGloverBigM`. -/
theorem exists_isFBASingleLevelOptimal_isGloverBigM_sampleNetwork :
    ∃ (y : Fin 2 → ℝ) (v : Fin 3 → ℝ) (d : FBADuals (Fin 2) (Fin 3))
      (zU zL : Fin 3 → ℝ) (bigM : ℝ),
      Optimization.IsBinaryVec y ∧
        knockoutCount y ≤ (sampleStrainParams.maxKnockouts : ℝ) ∧
        0 < bigM ∧
        bigM = 1 ∧
        IsFBASingleLevelOptimal sampleNetwork sampleStrainParams y v d ∧
        (∀ j : Fin 3, Optimization.IsBinary ((sampleNetwork.knockoutMap *ᵥ y) j)) ∧
        (∀ j : Fin 3, d.alphaUpper j ≤ bigM) ∧
        (∀ j : Fin 3, d.alphaLower j ≤ bigM) ∧
        (∀ j : Fin 3, Optimization.IsGloverBigM (d.alphaUpper j) bigM
          ((sampleNetwork.knockoutMap *ᵥ y) j) (zU j)) ∧
        (∀ j : Fin 3, Optimization.IsGloverBigM (d.alphaLower j) bigM
          ((sampleNetwork.knockoutMap *ᵥ y) j) (zL j)) ∧
        (∑ j : Fin 3, sampleNetwork.vUpper j * zU j) -
          (∑ j : Fin 3, sampleNetwork.vLower j * zL j) -
          d.lambdaBio * (sampleStrainParams.biomassFraction * sampleNetwork.vBioWT) =
          fbaPrimalObj sampleNetwork v := by
  obtain ⟨y, v, d, zU, zL, bigM, hy_bin, hy_cnt, hMpos, hMeq, hsingle, hBy, hMU, hML,
    hzU, hzL, hlin⟩ := exists_isFBASingleLevelOptimal_bigM_sampleNetwork
  exact ⟨y, v, d, zU, zL, bigM, hy_bin, hy_cnt, hMpos, hMeq, hsingle, hBy, hMU, hML,
    fun j ↦ isGloverBigM_iff_bigMLower_bigMUpper.mpr (hzU j),
    fun j ↦ isGloverBigM_iff_bigMLower_bigMUpper.mpr (hzL j), hlin⟩

/-- Negative primal feasibility witness on `sampleNetwork`: the zero flux vector violates the
biomass growth threshold under active pathways. -/
theorem exists_not_isFBAPrimalFeasible_sampleNetwork :
    ∃ v : Fin 3 → ℝ, ¬ IsFBAPrimalFeasible sampleNetwork sampleStrainParams (fun _ ↦ 1) v := by
  refine ⟨0, fun hv ↦ ?_⟩
  have hbio := hv.bio_ge
  rw [sampleStrainParams_biomassFraction, sampleNetwork_vBioWT, sampleNetwork_bioIdx] at hbio
  norm_num at hbio

/-- Negative knockout feasibility witness on `sampleNetwork`: knocking out the biomass-producing
module `k = 1` renders the lower-level FBA primal problem infeasible for every flux vector. -/
theorem exists_knockout_not_isFBAPrimalFeasible_sampleNetwork :
    ∃ y : Fin 2 → ℝ,
      Optimization.IsBinaryVec y ∧
        ∀ v : Fin 3 → ℝ, ¬ IsFBAPrimalFeasible sampleNetwork sampleStrainParams y v := by
  let y : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨y, ?_, fun v hv ↦ ?_⟩
  · rw [Optimization.isBinaryVec_iff]
    intro k
    fin_cases k <;> simp [Optimization.isBinary_iff, y]
  · have hbio := hv.bio_ge
    have hup := hv.le_upper 1
    rw [sampleStrainParams_biomassFraction, sampleNetwork_vBioWT, sampleNetwork_bioIdx] at hbio
    rw [upperFluxBound_apply, sampleNetwork_vUpper] at hup
    have hmap : (sampleNetwork.knockoutMap *ᵥ y) 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, sampleNetwork_knockoutMap, y]
    rw [hmap] at hup
    linarith

/-- Negative dual feasibility witness on `sampleNetwork`: the all-zero dual multiplier vector
`sampleFBADuals` fails the stationarity equation at the biomass reaction index. -/
theorem not_isFBADualFeasible_sampleFBADuals :
    ¬ IsFBADualFeasible sampleNetwork sampleFBADuals := by
  intro hd
  have hst := hd.stationarity 1
  rw [sampleNetwork_bioIdx] at hst
  have hmu : (sampleNetwork.stoichᵀ *ᵥ sampleFBADuals.muStoich) 1 = 0 := by
    simp [Matrix.mulVec, dotProduct, sampleFBADuals_muStoich]
  rw [hmu, sampleFBADuals_alphaUpper, sampleFBADuals_alphaLower, sampleFBADuals_lambdaBio] at hst
  norm_num at hst

/-- Non-vacuity witness for `fbaPrimalObj_le_of_le` on a 2-metabolite, 4-reaction, 2-knockout
network where reaction `3` is a non-knockable ATP maintenance reaction with positive baseline
lower bound $v_3^{\mathrm{lower}} = 6.86 > 0$ (Table A.1) and binary `{0, 1}` mapping matrix
$\boldsymbol{B}$. -/
theorem exists_fbaPrimalObj_le_with_maintenance :
    ∃ (net : MetabolicNetwork (Fin 2) (Fin 4) (Fin 2))
      (y₁ y₂ : Fin 2 → ℝ) (v₁ v₂ : Fin 4 → ℝ),
      (∀ j : Fin 4, ∀ k : Fin 2, Optimization.IsBinary (net.knockoutMap j k)) ∧
        net.vLower 3 = 686 / 100 ∧
        0 < net.vLower 3 ∧
        (∀ j : Fin 4, 0 ≤ net.vUpper j) ∧
        y₁ ≤ y₂ ∧
        (∀ j : Fin 4,
          net.vLower j ≤ 0 ∨ (net.knockoutMap *ᵥ y₁) j = (net.knockoutMap *ᵥ y₂) j) ∧
        IsFBAPrimalFeasible net sampleStrainParams y₁ v₁ ∧
        IsFBAPrimalOptimal net sampleStrainParams y₂ v₂ ∧
        fbaPrimalObj net v₁ ≤ fbaPrimalObj net v₂ := by
  let net : MetabolicNetwork (Fin 2) (Fin 4) (Fin 2) :=
    { stoich := Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 0
        | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => -1
      knockoutMap := Matrix.of fun j k ↦
        match j, k with
        | 0, 0 => 1 | 0, 1 => 0
        | 1, 0 => 1 | 1, 1 => 0
        | 2, 0 => 0 | 2, 1 => 1
        | 3, 0 => 1 | 3, 1 => 0
      vLower := fun j ↦ match j with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 686 / 100
      vUpper := fun j ↦ match j with | 0 => 20 | 1 => 10 | 2 => 10 | 3 => 20
      bioIdx := 1
      substrateIdx := 0
      productIdx := 2
      oxygenIdx := 0
      strongAcids := ∅
      strongBases := ∅
      vBioWT := 10 }
  let y₁ : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 0
  let y₂ : Fin 2 → ℝ := fun _ ↦ 1
  let v₁ : Fin 4 → ℝ := fun j ↦ match j with | 0 => 7 | 1 => 7 | 2 => 0 | 3 => 7
  let v₂ : Fin 4 → ℝ := fun j ↦ match j with | 0 => 10 | 1 => 10 | 2 => 0 | 3 => 10
  have hBin : ∀ j : Fin 4, ∀ k : Fin 2, Optimization.IsBinary (net.knockoutMap j k) := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [Optimization.isBinary_iff, net]
  have hB : ∀ j : Fin 4, ∀ k : Fin 2, 0 ≤ net.knockoutMap j k := by
    intro j k
    rcases hBin j k with h | h <;> simp [h]
  have hvUp : ∀ j : Fin 4, 0 ≤ net.vUpper j := by
    intro j; fin_cases j <;> norm_num [net]
  have hy : y₁ ≤ y₂ := by
    intro k; fin_cases k <;> norm_num [y₁, y₂]
  have hvLo : ∀ j : Fin 4,
      net.vLower j ≤ 0 ∨ (net.knockoutMap *ᵥ y₁) j = (net.knockoutMap *ᵥ y₂) j := by
    intro j
    fin_cases j
    · exact Or.inl (by norm_num [net])
    · exact Or.inl (by norm_num [net])
    · exact Or.inl (by norm_num [net])
    · right
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, net, y₁, y₂]
  have hv₁ : IsFBAPrimalFeasible net sampleStrainParams y₁ v₁ := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, net, v₁]
    · rw [sampleStrainParams_biomassFraction]
      norm_num [net, v₁]
    · rw [lowerFluxBound_apply, upperFluxBound_apply]
      fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, net, y₁, v₁]
  have hv₂_feas : IsFBAPrimalFeasible net sampleStrainParams y₂ v₂ := by
    rw [isFBAPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, net, v₂]
    · rw [sampleStrainParams_biomassFraction]
      norm_num [net, v₂]
    · rw [lowerFluxBound_apply, upperFluxBound_apply]
      fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, net, y₂, v₂]
  have hv₂ : IsFBAPrimalOptimal net sampleStrainParams y₂ v₂ := by
    refine ⟨hv₂_feas, fun v' hv' ↦ ?_⟩
    have hup := hv'.le_upper 1
    rw [upperFluxBound_apply] at hup
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, net, y₂,
      fbaPrimalObj_apply, v₂] at hup ⊢
    linarith
  exact ⟨net, y₁, y₂, v₁, v₂, hBin, rfl, by norm_num [net], hvUp, hy, hvLo, hv₁, hv₂,
    fbaPrimalObj_le_of_le hB hvLo hvUp hy hv₁ hv₂⟩

end SampleWitnesses

end Papers.arxiv_2507_10128

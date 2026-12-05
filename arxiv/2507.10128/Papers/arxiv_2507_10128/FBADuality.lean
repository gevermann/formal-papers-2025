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

public import Papers.arxiv_2507_10128.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower-Level FBA Linear Program and Strong-Duality Reformulation

Formalization of the lower-level Flux Balance Analysis (FBA) linear program and its single-level
strong-duality reformulation for the bilevel bioprocess optimization formulations `SimulKnock` and
`SimulKnockReactor` (`main.tex`, Sections 2.1 and 2.4). Knockout
monotonicity and Big-$M$ linearization of the bilinear dual-knockout terms are formalized in
`Papers.arxiv_2507_10128.FBALinearization`.

## Main declarations

- **Primal FBA**: `Papers.arxiv_2507_10128.fbaPrimalObj`,
  `Papers.arxiv_2507_10128.IsFBAPrimalFeasible`,
  `Papers.arxiv_2507_10128.IsFBAPrimalOptimal`, with `_def`, `@[simp, grind =]`, and projection
  APIs.
- **Dual FBA & single-level reformulation**: `Papers.arxiv_2507_10128.IsFBADualFeasible`,
  `Papers.arxiv_2507_10128.fbaDualObj`, `Papers.arxiv_2507_10128.IsFBADualOptimal`,
  `Papers.arxiv_2507_10128.IsFBASingleLevelOptimal`, with `_def`, `@[simp, grind =]`, and
  projection APIs.
- **Weak duality & complementary slackness**:
  `Papers.arxiv_2507_10128.fbaDualObj_sub_fbaPrimalObj_eq`,
  `Papers.arxiv_2507_10128.fba_weak_duality`,
  `Papers.arxiv_2507_10128.fba_complementary_slackness_iff`,
  `Papers.arxiv_2507_10128.isFBAPrimalOptimal_of_duality_gap_eq`,
  `Papers.arxiv_2507_10128.isFBADualOptimal_of_duality_gap_eq`.
- **Unconditional strong duality**:
  `Papers.arxiv_2507_10128.exists_isFBADualFeasible_of_isFBAPrimalOptimal`,
  `Papers.arxiv_2507_10128.exists_isFBADualOptimal_of_isFBAPrimalOptimal`,
  `Papers.arxiv_2507_10128.isFBAPrimalOptimal_iff_exists_isFBASingleLevelOptimal`.

## Source correspondence

`main.tex`:
- Section 2.1, Eqs. (5)–(6) (`\label{eq:max_growth}`–`\label{eq:lower_level_FBA}`, ll. 394–403):
  lower-level FBA linear program (`IsFBAPrimalFeasible`, `fbaPrimalObj`, `IsFBAPrimalOptimal`).
- Section 2.4 (ll. 768–774): strong-duality single-level reformulation (`IsFBADualFeasible`,
  `fbaDualObj`, `IsFBADualOptimal`, `IsFBASingleLevelOptimal`, and unconditional strong duality).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10128

open scoped Matrix

/-! ### Lower-level FBA primal problem -/

section PrimalFBA

variable {M R KO : Type*}

/-- Objective value $v_{\mathrm{bio}}$ maximized in the lower-level FBA linear program. -/
def fbaPrimalObj (net : MetabolicNetwork M R KO) (v : R → ℝ) : ℝ :=
  v net.bioIdx

lemma fbaPrimalObj_def (net : MetabolicNetwork M R KO) (v : R → ℝ) :
    fbaPrimalObj net v = v net.bioIdx := rfl

@[simp, grind =] lemma fbaPrimalObj_apply (net : MetabolicNetwork M R KO) (v : R → ℝ) :
    fbaPrimalObj net v = v net.bioIdx := rfl

section PrimalFeas
variable [Fintype R] [Fintype KO]

/-- Primal feasibility of a flux vector `v` in the lower-level FBA linear program under knockout
vector `y`: stoichiometric balance $\boldsymbol{S}\boldsymbol{v} = \boldsymbol{0}$, minimum
biomass threshold $v_{\mathrm{bio}} \ge f v_{\mathrm{bio,WT}}$, and knockout-scaled flux bounds
$v^{\mathrm{lower}}_j (\boldsymbol{B}\boldsymbol{y})_j \le v_j \le
v^{\mathrm{upper}}_j (\boldsymbol{B}\boldsymbol{y})_j$. -/
def IsFBAPrimalFeasible (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (v : R → ℝ) : Prop :=
  net.stoich *ᵥ v = 0 ∧
    sp.biomassFraction * net.vBioWT ≤ v net.bioIdx ∧
    ∀ j : R, lowerFluxBound net y j ≤ v j ∧ v j ≤ upperFluxBound net y j

lemma isFBAPrimalFeasible_def (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (v : R → ℝ) :
    IsFBAPrimalFeasible net sp y v =
      (net.stoich *ᵥ v = 0 ∧
        sp.biomassFraction * net.vBioWT ≤ v net.bioIdx ∧
        ∀ j : R, lowerFluxBound net y j ≤ v j ∧ v j ≤ upperFluxBound net y j) := rfl

variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v v' : R → ℝ}

@[simp, grind =] lemma isFBAPrimalFeasible_iff :
    IsFBAPrimalFeasible net sp y v ↔
      net.stoich *ᵥ v = 0 ∧
        sp.biomassFraction * net.vBioWT ≤ v net.bioIdx ∧
        ∀ j : R, lowerFluxBound net y j ≤ v j ∧ v j ≤ upperFluxBound net y j := .rfl

/-- A primal feasible flux vector satisfies stoichiometric steady state
$\boldsymbol{S}\boldsymbol{v} = \boldsymbol{0}$. -/
theorem IsFBAPrimalFeasible.stoich_eq (hv : IsFBAPrimalFeasible net sp y v) :
    net.stoich *ᵥ v = 0 := hv.1

/-- A primal feasible flux vector satisfies the wild-type biomass threshold
$v_{\mathrm{bio}} \ge f v_{\mathrm{bio,WT}}$. -/
theorem IsFBAPrimalFeasible.bio_ge (hv : IsFBAPrimalFeasible net sp y v) :
    sp.biomassFraction * net.vBioWT ≤ v net.bioIdx := hv.2.1

/-- A primal feasible flux vector satisfies the knockout-scaled lower flux bound at reaction `j`. -/
theorem IsFBAPrimalFeasible.lower_le (hv : IsFBAPrimalFeasible net sp y v) (j : R) :
    lowerFluxBound net y j ≤ v j := (hv.2.2 j).1

/-- A primal feasible flux vector satisfies the knockout-scaled upper flux bound at reaction `j`. -/
theorem IsFBAPrimalFeasible.le_upper (hv : IsFBAPrimalFeasible net sp y v) (j : R) :
    v j ≤ upperFluxBound net y j := (hv.2.2 j).2

/-- Primal optimality of a flux vector `v` in the lower-level FBA linear program: `v` is primal
feasible and maximizes `fbaPrimalObj net v` over all primal feasible flux vectors. -/
def IsFBAPrimalOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (v : R → ℝ) : Prop :=
  IsFBAPrimalFeasible net sp y v ∧
    ∀ v' : R → ℝ, IsFBAPrimalFeasible net sp y v' → fbaPrimalObj net v' ≤ fbaPrimalObj net v

lemma isFBAPrimalOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (v : R → ℝ) :
    IsFBAPrimalOptimal net sp y v =
      (IsFBAPrimalFeasible net sp y v ∧
        ∀ v' : R → ℝ, IsFBAPrimalFeasible net sp y v' →
          fbaPrimalObj net v' ≤ fbaPrimalObj net v) := rfl

@[simp, grind =] lemma isFBAPrimalOptimal_iff :
    IsFBAPrimalOptimal net sp y v ↔
      IsFBAPrimalFeasible net sp y v ∧
        ∀ v' : R → ℝ, IsFBAPrimalFeasible net sp y v' →
          fbaPrimalObj net v' ≤ fbaPrimalObj net v := .rfl

/-- A primal optimal FBA flux vector is primal feasible. -/
theorem IsFBAPrimalOptimal.isFBAPrimalFeasible (hv : IsFBAPrimalOptimal net sp y v) :
    IsFBAPrimalFeasible net sp y v := hv.1

/-- A primal optimal FBA flux vector attains at least the objective value of every primal feasible
flux vector. -/
theorem IsFBAPrimalOptimal.le_fbaPrimalObj (hv : IsFBAPrimalOptimal net sp y v)
    (hv' : IsFBAPrimalFeasible net sp y v') :
    fbaPrimalObj net v' ≤ fbaPrimalObj net v := hv.2 v' hv'

end PrimalFeas
end PrimalFBA

/-! ### Dual FBA problem and single-level optimality -/

section DualFBA

variable {M R KO : Type*}

/-- Dual feasibility for the lower-level FBA linear program: nonnegative multipliers
$\lambda_{\mathrm{bio}}, \boldsymbol{\alpha}^L, \boldsymbol{\alpha}^U \ge 0$ and dual
stationarity $(\boldsymbol{S}^\top \boldsymbol{\mu})_j + \alpha^U_j - \alpha^L_j =
(1 + \lambda_{\mathrm{bio}}) \mathbf{1}_{j = \mathrm{bio}}$. -/
def IsFBADualFeasible [Fintype M] [DecidableEq R]
    (net : MetabolicNetwork M R KO) (d : FBADuals M R) : Prop :=
  0 ≤ d.lambdaBio ∧
    (∀ j : R, 0 ≤ d.alphaLower j) ∧
    (∀ j : R, 0 ≤ d.alphaUpper j) ∧
    ∀ j : R,
      (net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j =
        (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0)

lemma isFBADualFeasible_def [Fintype M] [DecidableEq R]
    (net : MetabolicNetwork M R KO) (d : FBADuals M R) :
    IsFBADualFeasible net d =
      (0 ≤ d.lambdaBio ∧
        (∀ j : R, 0 ≤ d.alphaLower j) ∧
        (∀ j : R, 0 ≤ d.alphaUpper j) ∧
        ∀ j : R,
          (net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j =
            (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0)) := rfl

section DualFeasProj
variable [Fintype M] [DecidableEq R] {net : MetabolicNetwork M R KO} {d : FBADuals M R}

@[simp, grind =] lemma isFBADualFeasible_iff :
    IsFBADualFeasible net d ↔
      0 ≤ d.lambdaBio ∧
        (∀ j : R, 0 ≤ d.alphaLower j) ∧
        (∀ j : R, 0 ≤ d.alphaUpper j) ∧
        ∀ j : R,
          (net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j =
            (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0) := .rfl

/-- A dual feasible FBA solution has nonnegative biomass threshold multiplier
$\lambda_{\mathrm{bio}}$. -/
theorem IsFBADualFeasible.lambdaBio_nonneg (hd : IsFBADualFeasible net d) :
    0 ≤ d.lambdaBio := hd.1

/-- A dual feasible FBA solution has nonnegative lower flux bound multiplier at reaction `j`. -/
theorem IsFBADualFeasible.alphaLower_nonneg (hd : IsFBADualFeasible net d) (j : R) :
    0 ≤ d.alphaLower j := hd.2.1 j

/-- A dual feasible FBA solution has nonnegative upper flux bound multiplier at reaction `j`. -/
theorem IsFBADualFeasible.alphaUpper_nonneg (hd : IsFBADualFeasible net d) (j : R) :
    0 ≤ d.alphaUpper j := hd.2.2.1 j

/-- Dual stationarity equation at reaction `j` for a dual feasible FBA solution. -/
theorem IsFBADualFeasible.stationarity (hd : IsFBADualFeasible net d) (j : R) :
    (net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j =
      (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0) := hd.2.2.2 j

end DualFeasProj

section DualObjAndOpt
variable [Fintype R] [Fintype KO]

/-- Dual objective value minimized in the dual of the lower-level FBA linear program under
knockouts `y`. -/
def fbaDualObj (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (d : FBADuals M R) : ℝ :=
  ∑ j : R, d.alphaUpper j * upperFluxBound net y j -
    ∑ j : R, d.alphaLower j * lowerFluxBound net y j -
    d.lambdaBio * (sp.biomassFraction * net.vBioWT)

lemma fbaDualObj_def (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (d : FBADuals M R) :
    fbaDualObj net sp y d =
      ∑ j : R, d.alphaUpper j * upperFluxBound net y j -
        ∑ j : R, d.alphaLower j * lowerFluxBound net y j -
        d.lambdaBio * (sp.biomassFraction * net.vBioWT) := rfl

@[simp, grind =] lemma fbaDualObj_apply (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (d : FBADuals M R) :
    fbaDualObj net sp y d =
      ∑ j : R, d.alphaUpper j * upperFluxBound net y j -
        ∑ j : R, d.alphaLower j * lowerFluxBound net y j -
        d.lambdaBio * (sp.biomassFraction * net.vBioWT) := rfl

variable [Fintype M] [DecidableEq R]

/-- Dual optimality of `d` in the dual FBA linear program: `d` is dual feasible and minimizes
`fbaDualObj net sp y d` over all dual feasible multipliers. -/
def IsFBADualOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (d : FBADuals M R) : Prop :=
  IsFBADualFeasible net d ∧
    ∀ d' : FBADuals M R, IsFBADualFeasible net d' →
      fbaDualObj net sp y d ≤ fbaDualObj net sp y d'

lemma isFBADualOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (d : FBADuals M R) :
    IsFBADualOptimal net sp y d =
      (IsFBADualFeasible net d ∧
        ∀ d' : FBADuals M R, IsFBADualFeasible net d' →
          fbaDualObj net sp y d ≤ fbaDualObj net sp y d') := rfl

variable {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ}
  {v : R → ℝ} {d d' : FBADuals M R}

@[simp, grind =] lemma isFBADualOptimal_iff :
    IsFBADualOptimal net sp y d ↔
      IsFBADualFeasible net d ∧
        ∀ d' : FBADuals M R, IsFBADualFeasible net d' →
          fbaDualObj net sp y d ≤ fbaDualObj net sp y d' := .rfl

/-- A dual optimal FBA multiplier vector is dual feasible. -/
theorem IsFBADualOptimal.isFBADualFeasible (hd : IsFBADualOptimal net sp y d) :
    IsFBADualFeasible net d := hd.1

/-- A dual optimal FBA multiplier vector attains at most the dual objective of any dual feasible
multiplier vector. -/
theorem IsFBADualOptimal.fbaDualObj_le (hd : IsFBADualOptimal net sp y d)
    (hd' : IsFBADualFeasible net d') :
    fbaDualObj net sp y d ≤ fbaDualObj net sp y d' := hd.2 d' hd'

/-- Single-level strong-duality reformulation condition for lower-level FBA optimality: primal
feasibility of `v`, dual feasibility of `d`, and equality of dual and primal objectives. -/
def IsFBASingleLevelOptimal (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ)
    (v : R → ℝ) (d : FBADuals M R) : Prop :=
  IsFBAPrimalFeasible net sp y v ∧
    IsFBADualFeasible net d ∧
    fbaDualObj net sp y d = fbaPrimalObj net v

lemma isFBASingleLevelOptimal_def (net : MetabolicNetwork M R KO) (sp : StrainParams)
    (y : KO → ℝ) (v : R → ℝ) (d : FBADuals M R) :
    IsFBASingleLevelOptimal net sp y v d =
      (IsFBAPrimalFeasible net sp y v ∧
        IsFBADualFeasible net d ∧
        fbaDualObj net sp y d = fbaPrimalObj net v) := rfl

@[simp, grind =] lemma isFBASingleLevelOptimal_iff :
    IsFBASingleLevelOptimal net sp y v d ↔
      IsFBAPrimalFeasible net sp y v ∧
        IsFBADualFeasible net d ∧
        fbaDualObj net sp y d = fbaPrimalObj net v := .rfl

/-- A pair `(v, d)` satisfying `IsFBASingleLevelOptimal` has primal feasible `v`. -/
theorem IsFBASingleLevelOptimal.isFBAPrimalFeasible
    (h : IsFBASingleLevelOptimal net sp y v d) : IsFBAPrimalFeasible net sp y v := h.1

/-- A pair `(v, d)` satisfying `IsFBASingleLevelOptimal` has dual feasible `d`. -/
theorem IsFBASingleLevelOptimal.isFBADualFeasible
    (h : IsFBASingleLevelOptimal net sp y v d) : IsFBADualFeasible net d := h.2.1

/-- A pair `(v, d)` satisfying `IsFBASingleLevelOptimal` has zero duality gap. -/
theorem IsFBASingleLevelOptimal.obj_eq
    (h : IsFBASingleLevelOptimal net sp y v d) :
    fbaDualObj net sp y d = fbaPrimalObj net v := h.2.2

end DualObjAndOpt
end DualFBA

/-! ### Exact duality gap, weak duality, and complementary slackness -/

section WeakDualityAndComplementarySlackness

variable {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
  {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ}
  {v : R → ℝ} {d : FBADuals M R}

/-- Exact FBA duality gap identity for any flux vector `v` satisfying stoichiometric balance
$\boldsymbol{S}\boldsymbol{v} = \boldsymbol{0}$ and any dual multipliers `d` satisfying dual
stationarity. -/
theorem fbaDualObj_sub_fbaPrimalObj_eq
    (hv : net.stoich *ᵥ v = 0)
    (hd : ∀ j : R,
      (net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j =
        (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0)) :
    fbaDualObj net sp y d - fbaPrimalObj net v =
      (∑ j : R, d.alphaUpper j * (upperFluxBound net y j - v j)) +
        (∑ j : R, d.alphaLower j * (v j - lowerFluxBound net y j)) +
        d.lambdaBio * (v net.bioIdx - sp.biomassFraction * net.vBioWT) := by
  have hzero : ∑ j : R, (net.stoichᵀ *ᵥ d.muStoich) j * v j = 0 := by
    calc
      ∑ j : R, (net.stoichᵀ *ᵥ d.muStoich) j * v j
          = (net.stoichᵀ *ᵥ d.muStoich) ⬝ᵥ v := rfl
      _ = d.muStoich ⬝ᵥ (net.stoich *ᵥ v) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = 0 := by rw [hv, dotProduct_zero]
  have hsum :
      ∑ j : R, ((net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j) * v j =
        ∑ j : R, (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0) * v j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hd j]
  have hlhs :
      ∑ j : R, ((net.stoichᵀ *ᵥ d.muStoich) j + d.alphaUpper j - d.alphaLower j) * v j =
        (∑ j : R, d.alphaUpper j * v j) - ∑ j : R, d.alphaLower j * v j := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hzero, zero_add]
  have hrhs :
      ∑ j : R, (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0) * v j =
        (1 + d.lambdaBio) * v net.bioIdx := by
    rw [Finset.sum_eq_single net.bioIdx]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ net.bioIdx))
  have hlin :
      v net.bioIdx + d.lambdaBio * v net.bioIdx =
        (∑ j : R, d.alphaUpper j * v j) - ∑ j : R, d.alphaLower j * v j := by
    linarith [hsum, hlhs, hrhs]
  rw [fbaDualObj_apply, fbaPrimalObj_apply]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith [hlin]

/-- **Weak duality for the lower-level FBA linear program**: every primal feasible flux vector
has objective at most the dual objective of any dual feasible multiplier vector. -/
theorem fba_weak_duality
    (hv : IsFBAPrimalFeasible net sp y v) (hd : IsFBADualFeasible net d) :
    fbaPrimalObj net v ≤ fbaDualObj net sp y d := by
  have hgap := fbaDualObj_sub_fbaPrimalObj_eq (sp := sp) (y := y) hv.stoich_eq hd.stationarity
  have hU : 0 ≤ ∑ j : R, d.alphaUpper j * (upperFluxBound net y j - v j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.alphaUpper_nonneg j) (sub_nonneg.mpr (hv.le_upper j))
  have hL : 0 ≤ ∑ j : R, d.alphaLower j * (v j - lowerFluxBound net y j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.alphaLower_nonneg j) (sub_nonneg.mpr (hv.lower_le j))
  have hB : 0 ≤ d.lambdaBio * (v net.bioIdx - sp.biomassFraction * net.vBioWT) :=
    mul_nonneg hd.lambdaBio_nonneg (sub_nonneg.mpr hv.bio_ge)
  linarith

/-- **Complementary slackness characterization for lower-level FBA**: for primal feasible `v` and
dual feasible `d`, zero duality gap holds if and only if all upper bound, lower bound, and biomass
threshold complementarity products vanish. -/
theorem fba_complementary_slackness_iff
    (hv : IsFBAPrimalFeasible net sp y v) (hd : IsFBADualFeasible net d) :
    fbaDualObj net sp y d = fbaPrimalObj net v ↔
      (∀ j : R, d.alphaUpper j * (upperFluxBound net y j - v j) = 0) ∧
      (∀ j : R, d.alphaLower j * (v j - lowerFluxBound net y j) = 0) ∧
      d.lambdaBio * (v net.bioIdx - sp.biomassFraction * net.vBioWT) = 0 := by
  have hU : 0 ≤ ∑ j : R, d.alphaUpper j * (upperFluxBound net y j - v j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.alphaUpper_nonneg j) (sub_nonneg.mpr (hv.le_upper j))
  have hL : 0 ≤ ∑ j : R, d.alphaLower j * (v j - lowerFluxBound net y j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.alphaLower_nonneg j) (sub_nonneg.mpr (hv.lower_le j))
  have hB : 0 ≤ d.lambdaBio * (v net.bioIdx - sp.biomassFraction * net.vBioWT) :=
    mul_nonneg hd.lambdaBio_nonneg (sub_nonneg.mpr hv.bio_ge)
  rw [← sub_eq_zero, fbaDualObj_sub_fbaPrimalObj_eq hv.stoich_eq hd.stationarity,
    add_eq_zero_iff_of_nonneg (add_nonneg hU hL) hB, add_eq_zero_iff_of_nonneg hU hL,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hd.alphaUpper_nonneg j) (sub_nonneg.mpr (hv.le_upper j)),
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hd.alphaLower_nonneg j) (sub_nonneg.mpr (hv.lower_le j))]
  simp only [Finset.mem_univ, true_implies, and_assoc]

/-- Zero duality gap with dual feasible `d` certifies primal optimality of `v`. -/
theorem isFBAPrimalOptimal_of_duality_gap_eq
    (hv : IsFBAPrimalFeasible net sp y v) (hd : IsFBADualFeasible net d)
    (hgap : fbaDualObj net sp y d = fbaPrimalObj net v) :
    IsFBAPrimalOptimal net sp y v :=
  ⟨hv, fun _ hv' ↦ (fba_weak_duality hv' hd).trans_eq hgap⟩

/-- Zero duality gap with primal feasible `v` certifies dual optimality of `d`. -/
theorem isFBADualOptimal_of_duality_gap_eq
    (hv : IsFBAPrimalFeasible net sp y v) (hd : IsFBADualFeasible net d)
    (hgap : fbaDualObj net sp y d = fbaPrimalObj net v) :
    IsFBADualOptimal net sp y d :=
  ⟨hd, fun _ hd' ↦ hgap.trans_le (fba_weak_duality hv hd')⟩

/-- Any pair `(v, d)` satisfying `IsFBASingleLevelOptimal` yields primal optimality of `v`. -/
theorem IsFBASingleLevelOptimal.isFBAPrimalOptimal
    (h : IsFBASingleLevelOptimal net sp y v d) :
    IsFBAPrimalOptimal net sp y v :=
  isFBAPrimalOptimal_of_duality_gap_eq h.isFBAPrimalFeasible h.isFBADualFeasible h.obj_eq

/-- Any pair `(v, d)` satisfying `IsFBASingleLevelOptimal` yields dual optimality of `d`. -/
theorem IsFBASingleLevelOptimal.isFBADualOptimal
    (h : IsFBASingleLevelOptimal net sp y v d) :
    IsFBADualOptimal net sp y d :=
  isFBADualOptimal_of_duality_gap_eq h.isFBAPrimalFeasible h.isFBADualFeasible h.obj_eq

end WeakDualityAndComplementarySlackness

/-! ### Unconditional strong duality for the lower-level FBA linear program -/

section StrongDuality

private def fbaShiftedMatrix {M R : Type*} [DecidableEq R]
    (S : Matrix M R ℝ) (bio : R) : Matrix ((M ⊕ M) ⊕ (Unit ⊕ R)) R ℝ :=
  Matrix.of fun r j ↦
    match r with
    | .inl (.inl i) => S i j
    | .inl (.inr i) => -S i j
    | .inr (.inl ()) => if j = bio then (1 : ℝ) else 0
    | .inr (.inr j') => if j' = j then (-1 : ℝ) else 0

private def fbaShiftedRhs {M R KO : Type*} [Fintype R] [Fintype KO]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ) :
    (M ⊕ M) ⊕ (Unit ⊕ R) → ℝ :=
  let l : R → ℝ := fun j ↦ lowerFluxBound net y j
  let u : R → ℝ := fun j ↦ upperFluxBound net y j
  Sum.elim (Sum.elim (-(net.stoich *ᵥ l)) (net.stoich *ᵥ l))
    (Sum.elim (fun _ ↦ sp.biomassFraction * net.vBioWT - l net.bioIdx)
      (fun j' ↦ l j' - u j'))

private def fbaShiftedCost {R : Type*} [DecidableEq R] (bio : R) : R → ℝ :=
  fun j ↦ if j = bio then (-1 : ℝ) else 0

private lemma fbaShiftedMatrix_mulVec {M R : Type*} [Fintype R] [DecidableEq R]
    (S : Matrix M R ℝ) (bio : R) (w : R → ℝ) :
    (∀ i : M, (fbaShiftedMatrix S bio *ᵥ w) (.inl (.inl i)) = (S *ᵥ w) i) ∧
    (∀ i : M, (fbaShiftedMatrix S bio *ᵥ w) (.inl (.inr i)) = -(S *ᵥ w) i) ∧
    ((fbaShiftedMatrix S bio *ᵥ w) (.inr (.inl ())) = w bio) ∧
    (∀ j' : R, (fbaShiftedMatrix S bio *ᵥ w) (.inr (.inr j')) = -w j') := by
  refine ⟨fun i ↦ rfl, fun i ↦ ?_, ?_, fun j' ↦ ?_⟩
  · simp [fbaShiftedMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  · simp only [fbaShiftedMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
      one_mul, zero_mul]
    rw [Finset.sum_eq_single bio]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ bio))
  · simp only [fbaShiftedMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
      neg_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j']
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j'))

private lemma fbaShiftedCost_dotProduct {R : Type*} [Fintype R] [DecidableEq R]
    (bio : R) (w : R → ℝ) :
    fbaShiftedCost bio ⬝ᵥ w = -w bio := by
  simp only [fbaShiftedCost, dotProduct, ite_mul, neg_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single bio]
  · simp
  · intro j _ hj; simp [hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ bio))

private lemma isIneqPrimalFeasible_fbaShifted_iff {M R KO : Type*}
    [Fintype R] [Fintype KO] [DecidableEq R]
    (net : MetabolicNetwork M R KO) (sp : StrainParams) (y : KO → ℝ) (w' : R → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible
        (fbaShiftedMatrix net.stoich net.bioIdx) (fbaShiftedRhs net sp y) w' ↔
      IsFBAPrimalFeasible net sp y (fun j ↦ w' j + lowerFluxBound net y j) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isFBAPrimalFeasible_iff]
  obtain ⟨h1, h2, h3, h4⟩ := fbaShiftedMatrix_mulVec net.stoich net.bioIdx w'
  let l : R → ℝ := fun j ↦ lowerFluxBound net y j
  have hadd : ∀ i : M, (net.stoich *ᵥ fun j ↦ w' j + l j) i =
      (net.stoich *ᵥ w') i + (net.stoich *ᵥ l) i := fun i ↦ by
    change (net.stoich *ᵥ (w' + l)) i = _
    rw [Matrix.mulVec_add, Pi.add_apply]
  constructor
  · rintro ⟨hMul, hNonneg⟩
    refine ⟨funext fun i ↦ ?_, ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · have hpos := hMul (.inl (.inl i))
      have hneg := hMul (.inl (.inr i))
      simp only [fbaShiftedRhs, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply] at hpos hneg
      rw [h1 i] at hpos; rw [h2 i] at hneg
      have ha := hadd i; rw [Pi.zero_apply]; linarith
    · have hbio := hMul (.inr (.inl ()))
      simp only [fbaShiftedRhs, Sum.elim_inr, Sum.elim_inl] at hbio
      rw [h3] at hbio; linarith
    · exact le_add_of_nonneg_left (hNonneg j)
    · have hup := hMul (.inr (.inr j))
      simp only [fbaShiftedRhs, Sum.elim_inr] at hup
      rw [h4 j] at hup; linarith
  · rintro ⟨hStoich, hBio, hBounds⟩
    refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩
    · rcases r with (i | i) | (_ | j')
      · simp only [fbaShiftedRhs, Sum.elim_inl, Pi.neg_apply]
        rw [h1 i]
        have hi : (net.stoich *ᵥ fun j ↦ w' j + l j) i = 0 :=
          (congrFun hStoich i).trans (Pi.zero_apply i)
        linarith [hadd i]
      · simp only [fbaShiftedRhs, Sum.elim_inl, Sum.elim_inr]
        rw [h2 i]
        have hi : (net.stoich *ᵥ fun j ↦ w' j + l j) i = 0 :=
          (congrFun hStoich i).trans (Pi.zero_apply i)
        linarith [hadd i]
      · simp only [fbaShiftedRhs, Sum.elim_inr, Sum.elim_inl]
        rw [h3]; linarith
      · simp only [fbaShiftedRhs, Sum.elim_inr]
        rw [h4 j']; linarith [(hBounds j').2]
    · linarith [(hBounds j).1]

private lemma fbaShiftedMatrix_transpose_mulVec {M R : Type*}
    [Fintype M] [Fintype R] [DecidableEq R] (S : Matrix M R ℝ) (bio : R)
    (z : (M ⊕ M) ⊕ (Unit ⊕ R) → ℝ) (j : R) :
    ((fbaShiftedMatrix S bio)ᵀ *ᵥ z) j =
      -(Sᵀ *ᵥ fun i ↦ z (.inl (.inr i)) - z (.inl (.inl i))) j +
        z (.inr (.inl ())) * (if j = bio then (1 : ℝ) else 0) - z (.inr (.inr j)) := by
  let mu : M → ℝ := fun i ↦ z (.inl (.inr i)) - z (.inl (.inl i))
  have hmu :
      ∑ i : M, S i j * mu i =
        (∑ i : M, S i j * z (.inl (.inr i))) - ∑ i : M, S i j * z (.inl (.inl i)) := by
    simp [mu, mul_sub, Finset.sum_sub_distrib]
  simp only [fbaShiftedMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, neg_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib]
  have hlam : z (.inr (.inl default)) = z (.inr (.inl ())) := rfl
  have hsplit : (if j = bio then z (.inr (.inl default)) else 0) =
      z (.inr (.inl ())) * (if j = bio then (1 : ℝ) else 0) := by
    rw [hlam]; split_ifs <;> simp
  rw [hmu, hsplit]
  ring

private lemma fbaShiftedRhs_dotProduct {M R KO : Type*}
    [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]
    {net : MetabolicNetwork M R KO} (sp : StrainParams) (y : KO → ℝ)
    {d : FBADuals M R} (hd : IsFBADualFeasible net d)
    {z : (M ⊕ M) ⊕ (Unit ⊕ R) → ℝ}
    (hmu : d.muStoich = fun i ↦ z (.inl (.inr i)) - z (.inl (.inl i)))
    (hlam : d.lambdaBio = z (.inr (.inl ())))
    (hup : d.alphaUpper = fun j ↦ z (.inr (.inr j))) :
    fbaShiftedRhs net sp y ⬝ᵥ z =
      lowerFluxBound net y net.bioIdx - fbaDualObj net sp y d := by
  let l : R → ℝ := fun j ↦ lowerFluxBound net y j
  let u : R → ℝ := fun j ↦ upperFluxBound net y j
  have hmu_dot : (net.stoich *ᵥ l) ⬝ᵥ d.muStoich =
      ∑ j : R, (net.stoichᵀ *ᵥ d.muStoich) j * l j := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  have hsum_st :
      (∑ j : R, (net.stoichᵀ *ᵥ d.muStoich) j * l j) + ∑ j : R, d.alphaUpper j * l j =
        (∑ j : R, d.alphaLower j * l j) + (1 + d.lambdaBio) * l net.bioIdx := by
    have hpoint : ∀ j : R,
        (net.stoichᵀ *ᵥ d.muStoich) j * l j + d.alphaUpper j * l j =
          d.alphaLower j * l j +
            (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0) * l j := fun j ↦ by
      have hs := congrArg (· * l j) (hd.stationarity j)
      simp only [sub_mul, add_mul] at hs
      linarith
    have hsum_pt := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hpoint j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
    have hbio :
        ∑ j : R, (1 + d.lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0) * l j =
          (1 + d.lambdaBio) * l net.bioIdx := by
      rw [Finset.sum_eq_single net.bioIdx]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ net.bioIdx))
    linarith
  have hsum_u : ∑ j : R, (l j - u j) * d.alphaUpper j =
      (∑ j : R, d.alphaUpper j * l j) - ∑ j : R, d.alphaUpper j * u j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hl1 : ∑ j : R, l j * d.alphaUpper j = ∑ j : R, d.alphaUpper j * l j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hu1 : ∑ j : R, u j * d.alphaUpper j = ∑ j : R, d.alphaUpper j * u j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hmu_expand :
      (∑ i : M, -(net.stoich *ᵥ l) i * z (.inl (.inl i))) +
          ∑ i : M, (net.stoich *ᵥ l) i * z (.inl (.inr i)) =
        (net.stoich *ᵥ l) ⬝ᵥ d.muStoich := by
    simp only [hmu, dotProduct, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
    ring
  simp only [fbaShiftedRhs, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
  have hlam0 : z (.inr (.inl default)) = d.lambdaBio := hlam.symm
  have hup_fn : ∀ j : R, z (.inr (.inr j)) = d.alphaUpper j := fun j ↦ congrFun hup.symm j
  simp only [hup_fn]
  rw [hlam0, hmu_expand, hmu_dot, hsum_u, fbaDualObj_apply]
  dsimp only [l, u] at *
  linarith

section StrongDualityVars

variable {M R KO : Type*} [Fintype M] [Fintype R] [Fintype KO] [DecidableEq R]

/-- **Unconditional strong duality for lower-level FBA (primal optimal to dual feasible)**:
every primal optimal flux vector `v` admits a dual feasible multiplier vector `d` attaining zero
duality gap `fbaDualObj net sp y d = fbaPrimalObj net v`. -/
theorem exists_isFBADualFeasible_of_isFBAPrimalOptimal
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v : R → ℝ}
    (hv : IsFBAPrimalOptimal net sp y v) :
    ∃ d : FBADuals M R, IsFBADualFeasible net d ∧ fbaDualObj net sp y d = fbaPrimalObj net v := by
  let l : R → ℝ := fun j ↦ lowerFluxBound net y j
  let w : R → ℝ := fun j ↦ v j - l j
  have hw_eq : (fun j ↦ w j + l j) = v := funext fun j ↦ sub_add_cancel (v j) (l j)
  have hw_opt :
      LinearProgramming.IsIneqPrimalOptimal
        (fbaShiftedMatrix net.stoich net.bioIdx) (fbaShiftedRhs net sp y)
        (fbaShiftedCost net.bioIdx) w := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨(isIneqPrimalFeasible_fbaShifted_iff net sp y w).mpr
        (by rw [hw_eq]; exact hv.isFBAPrimalFeasible), fun w' hw' ↦ ?_⟩
    have hle := hv.le_fbaPrimalObj ((isIneqPrimalFeasible_fbaShifted_iff net sp y w').mp hw')
    simp only [fbaPrimalObj_apply] at hle
    rw [fbaShiftedCost_dotProduct, fbaShiftedCost_dotProduct]
    dsimp only [w]
    linarith
  obtain ⟨z, hz, hEq⟩ := LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hw_opt
  let muStoich : M → ℝ := fun i ↦ z (.inl (.inr i)) - z (.inl (.inl i))
  let lambdaBio : ℝ := z (.inr (.inl ()))
  let alphaUpper : R → ℝ := fun j ↦ z (.inr (.inr j))
  let alphaLower : R → ℝ := fun j ↦
    (net.stoichᵀ *ᵥ muStoich) j + alphaUpper j -
      (1 + lambdaBio) * (if j = net.bioIdx then (1 : ℝ) else 0)
  let d : FBADuals M R := ⟨muStoich, lambdaBio, alphaLower, alphaUpper⟩
  have hd_feas : IsFBADualFeasible net d := by
    rw [isFBADualFeasible_iff]
    refine ⟨hz.nonneg (.inr (.inl ())), fun j ↦ ?_, fun j ↦ hz.nonneg (.inr (.inr j)), fun j ↦ ?_⟩
    · have hle := hz.le j
      rw [fbaShiftedMatrix_transpose_mulVec] at hle
      have hcj : fbaShiftedCost net.bioIdx j = -(if j = net.bioIdx then (1 : ℝ) else 0) := by
        dsimp [fbaShiftedCost]; split_ifs <;> norm_num
      dsimp [d, alphaLower]
      linarith
    · dsimp [d, alphaLower]; ring
  have hbz := fbaShiftedRhs_dotProduct sp y hd_feas (z := z) rfl rfl rfl
  have hcw : fbaShiftedCost net.bioIdx ⬝ᵥ w = l net.bioIdx - fbaPrimalObj net v := by
    rw [fbaShiftedCost_dotProduct, fbaPrimalObj_apply]
    dsimp [w]
    ring
  exact ⟨d, hd_feas, by linarith⟩

/-- **Unconditional strong duality for lower-level FBA (primal optimal to dual optimal)**:
every primal optimal flux vector `v` admits a dual optimal multiplier vector `d` attaining equal
objective value `fbaDualObj net sp y d = fbaPrimalObj net v`. -/
theorem exists_isFBADualOptimal_of_isFBAPrimalOptimal
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v : R → ℝ}
    (hv : IsFBAPrimalOptimal net sp y v) :
    ∃ d : FBADuals M R,
      IsFBADualOptimal net sp y d ∧ fbaDualObj net sp y d = fbaPrimalObj net v := by
  obtain ⟨d, hd, hEq⟩ := exists_isFBADualFeasible_of_isFBAPrimalOptimal hv
  exact ⟨d, isFBADualOptimal_of_duality_gap_eq hv.isFBAPrimalFeasible hd hEq, hEq⟩

/-- **Single-level strong-duality reformulation equivalence**: a flux vector `v` is optimal for
the lower-level FBA linear program if and only if there exist dual multipliers `d` satisfying
`IsFBASingleLevelOptimal net sp y v d`. -/
theorem isFBAPrimalOptimal_iff_exists_isFBASingleLevelOptimal
    {net : MetabolicNetwork M R KO} {sp : StrainParams} {y : KO → ℝ} {v : R → ℝ} :
    IsFBAPrimalOptimal net sp y v ↔
      ∃ d : FBADuals M R, IsFBASingleLevelOptimal net sp y v d := by
  refine ⟨fun hv ↦ ?_, fun ⟨d, hsingle⟩ ↦ hsingle.isFBAPrimalOptimal⟩
  obtain ⟨d, hd, hEq⟩ := exists_isFBADualFeasible_of_isFBAPrimalOptimal hv
  exact ⟨d, hv.isFBAPrimalFeasible, hd, hEq⟩

end StrongDualityVars
end StrongDuality

end Papers.arxiv_2507_10128

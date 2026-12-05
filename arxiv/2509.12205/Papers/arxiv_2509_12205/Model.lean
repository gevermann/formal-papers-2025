module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205 (2025-09-15), https://arxiv.org/abs/2509.12205. Original paper
   copyright (c) 2025 Achraf Bouhmady, Mustapha Serhani, and Nadia Raissi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dynamic Production–Inventory–Quality Viability Model and Carathéodory Trajectories

Formalizes the production–inventory–quality dynamical model, constraint and target boxes,
admissible measurable controls, vector fields, planar Lipschitz continuity, and Carathéodory
ODE trajectories for the viability and Hamilton–Jacobi–Bellman framework. (Equilibrium, Hurwitz
stability, short- and long-term Hamiltonians, Tables 1–2, and discrepancy witnesses live in
`Papers/arxiv_2509_12205/Hamiltonians.lean`.)

## Main declarations

* **Parameters and dynamics**: `ProductionParameters` (`.Nonneg`, `.HasH1`), `ShortTermConstraints`
  (`.Valid`), `LongTermConstraints` (`.Valid`), `linearDemand`, `quadraticPriceDemand`,
  `qualityDynamics`, `prodRateDynamics`, with partial derivatives and monotonicity lemmas.
* **Domains, boxes, and controls**: `shortTermStateDomain`, `shortTermConstraintSet`,
  `shortTermTargetSet`, `longTermStateDomain`, `longTermConstraintSet`, `longTermTargetSet`,
  `shortTermControlBox`, `longTermControlBox`, `fullControlBox`, `IsBoxControlOn`, `IsBoxControl`,
  `IsAdmissibleShortTermControl`, `IsAdmissibleLongTermControl`.
* **Vector fields and trajectories**: `shortTermField`, `shortTermStateMatrix`, `shortTermOffset`,
  `shortTermFieldLip`, `shortTermFieldBound`, `shortTermTraj`, `longTermField`,
  `longTermFieldLip`, `longTermFieldBound`, `longTermTraj`, with Carathéodory well-posedness,
  uniqueness, concatenation, piecewise gluing, Grönwall Lipschitz, and displacement bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Sections 2–3 (`lines 80–203`), Section 4 dynamics and Lemma 4.1 (`lines 206–291`), and
Section 5 dynamics/constraints (`lines 619–666`).

## Formalization notes

None in this module (the Lemma 4.1 matrix-row-swap discrepancy is witnessed in
`Papers/arxiv_2509_12205/Hamiltonians.lean` alongside Table 1 parameters).
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_12205

/-! ### 1. Parameters, Constraints, and Demand/Component Dynamics -/

section ParametersAndDynamics

/-- Structural parameters of the dynamic production–inventory–quality model. -/
@[ext]
structure ProductionParameters where
  /-- Advertising effectiveness coefficient `ρ`. -/
  ρ : ℝ
  /-- Baseline demand intercept `a`. -/
  a : ℝ
  /-- Price sensitivity coefficient `b`. -/
  b : ℝ
  /-- Quality impact coefficient `c`. -/
  c : ℝ
  /-- Inventory deterioration rate `θ`. -/
  θ : ℝ
  /-- Quality degradation rate `δ`. -/
  δ : ℝ
  /-- Production responsiveness to market demand `α`. -/
  α : ℝ
  /-- Production sensitivity to inventory `β`. -/
  β : ℝ
  /-- Production productivity decline rate `γ`. -/
  γ : ℝ
  /-- Minimum admissible product price `p̲`. -/
  pMin : ℝ
  /-- Maximum admissible product price `p̄`. -/
  pMax : ℝ
  /-- Maximum admissible advertising effort `Ū`. -/
  uMax : ℝ

/-- Nonnegativity of dynamic parameters, price floor, and maximum advertising effort. -/
def ProductionParameters.Nonneg (P : ProductionParameters) : Prop :=
  0 ≤ P.ρ ∧ 0 ≤ P.a ∧ 0 ≤ P.b ∧ 0 ≤ P.c ∧ 0 ≤ P.θ ∧ 0 ≤ P.δ ∧
    0 ≤ P.α ∧ 0 ≤ P.β ∧ 0 ≤ P.γ ∧ 0 ≤ P.pMin ∧ 0 ≤ P.uMax

/-- Standing assumption `H₁` (`γ < α`). -/
def ProductionParameters.HasH1 (P : ProductionParameters) : Prop := P.γ < P.α

@[simp, grind =]
theorem ProductionParameters.nonneg_iff (P : ProductionParameters) :
    P.Nonneg ↔ 0 ≤ P.ρ ∧ 0 ≤ P.a ∧ 0 ≤ P.b ∧ 0 ≤ P.c ∧ 0 ≤ P.θ ∧ 0 ≤ P.δ ∧
      0 ≤ P.α ∧ 0 ≤ P.β ∧ 0 ≤ P.γ ∧ 0 ≤ P.pMin ∧ 0 ≤ P.uMax := Iff.rfl

@[simp, grind =]
theorem ProductionParameters.hasH1_iff (P : ProductionParameters) :
    P.HasH1 ↔ P.γ < P.α := Iff.rfl

/-- Box bounds for short-term constraint `K̂` and target `C`. -/
@[ext]
structure ShortTermConstraints where
  /-- Lower production rate bound `P_min`. -/
  prodMin : ℝ
  /-- Upper production rate bound `P_max`. -/
  prodMax : ℝ
  /-- Lower inventory bound `I_min`. -/
  invMin : ℝ
  /-- Upper inventory bound `I_max`. -/
  invMax : ℝ
  /-- Lower target production threshold `P̃`. -/
  prodTarget : ℝ
  /-- Lower target inventory threshold `Ĩ`. -/
  invTarget : ℝ

/-- Validity predicate for `ShortTermConstraints`: nonnegative bounds with `C ⊆ K̂` nonempty. -/
def ShortTermConstraints.Valid (S : ShortTermConstraints) : Prop :=
  0 ≤ S.prodMin ∧ S.prodMin ≤ S.prodTarget ∧ S.prodTarget ≤ S.prodMax ∧
    0 ≤ S.invMin ∧ S.invMin ≤ S.invTarget ∧ S.invTarget ≤ S.invMax

@[simp, grind =]
theorem ShortTermConstraints.valid_iff (S : ShortTermConstraints) :
    S.Valid ↔ 0 ≤ S.prodMin ∧ S.prodMin ≤ S.prodTarget ∧ S.prodTarget ≤ S.prodMax ∧
      0 ≤ S.invMin ∧ S.invMin ≤ S.invTarget ∧ S.invTarget ≤ S.invMax := Iff.rfl

/-- Box bounds for long-term constraint `K` and target `C'`. -/
@[ext]
structure LongTermConstraints where
  /-- Lower production rate bound `P_min`. -/
  prodMin : ℝ
  /-- Upper production rate bound `P_max`. -/
  prodMax : ℝ
  /-- Lower quality bound `q_min`. -/
  qualMin : ℝ
  /-- Upper quality bound `q_max`. -/
  qualMax : ℝ
  /-- Lower inventory bound `I_min`. -/
  invMin : ℝ
  /-- Upper inventory bound `I_max`. -/
  invMax : ℝ
  /-- Lower target production threshold. -/
  prodTargetMin : ℝ
  /-- Upper target production threshold. -/
  prodTargetMax : ℝ
  /-- Lower target quality threshold `q'`. -/
  qualTargetMin : ℝ
  /-- Upper target quality threshold `q̃`. -/
  qualTargetMax : ℝ
  /-- Lower target inventory threshold. -/
  invTargetMin : ℝ
  /-- Upper target inventory threshold. -/
  invTargetMax : ℝ

/-- Validity predicate for `LongTermConstraints`: nonnegative bounds with `C' ⊆ K` nonempty. -/
def LongTermConstraints.Valid (L : LongTermConstraints) : Prop :=
  0 ≤ L.prodMin ∧ L.prodMin ≤ L.prodTargetMin ∧ L.prodTargetMin ≤ L.prodTargetMax ∧
    L.prodTargetMax ≤ L.prodMax ∧ 0 ≤ L.qualMin ∧ L.qualMin ≤ L.qualTargetMin ∧
    L.qualTargetMin ≤ L.qualTargetMax ∧ L.qualTargetMax ≤ L.qualMax ∧ 0 ≤ L.invMin ∧
    L.invMin ≤ L.invTargetMin ∧ L.invTargetMin ≤ L.invTargetMax ∧ L.invTargetMax ≤ L.invMax

@[simp, grind =]
theorem LongTermConstraints.valid_iff (L : LongTermConstraints) :
    L.Valid ↔ 0 ≤ L.prodMin ∧ L.prodMin ≤ L.prodTargetMin ∧ L.prodTargetMin ≤ L.prodTargetMax ∧
      L.prodTargetMax ≤ L.prodMax ∧ 0 ≤ L.qualMin ∧ L.qualMin ≤ L.qualTargetMin ∧
      L.qualTargetMin ≤ L.qualTargetMax ∧ L.qualTargetMax ≤ L.qualMax ∧ 0 ≤ L.invMin ∧
      L.invMin ≤ L.invTargetMin ∧ L.invTargetMin ≤ L.invTargetMax ∧
      L.invTargetMax ≤ L.invMax := Iff.rfl

/-- Linear market demand `D(p, U, q) = ρ U (a - b p + c q)`. -/
def linearDemand (ρ a b c p U q : ℝ) : ℝ := ρ * U * (a - b * p + c * q)

/-- Defining equation for `linearDemand`. -/
theorem linearDemand_def (ρ a b c p U q : ℝ) :
    linearDemand ρ a b c p U q = ρ * U * (a - b * p + c * q) := rfl

/-- Partial derivative of `linearDemand` with respect to price `p`. -/
theorem hasDerivAt_linearDemand_price (ρ a b c p U q : ℝ) :
    HasDerivAt (fun x ↦ linearDemand ρ a b c x U q) (-(ρ * U * b)) p :=
  ((((hasDerivAt_id' p).const_mul b).const_sub a).add_const (c * q)).const_mul (ρ * U)
    |>.congr_deriv (by ring)

/-- `linearDemand` is strictly decreasing in `p` when `0 < ρ, U, b`. -/
theorem linearDemand_strictAnti_price {ρ a b c U q : ℝ} (hρ : 0 < ρ) (hU : 0 < U) (hb : 0 < b) :
    StrictAnti (fun p ↦ linearDemand ρ a b c p U q) := fun _ _ hp ↦
  mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hp hb]) (mul_pos hρ hU)

/-- Partial derivative of `linearDemand` with respect to advertising `U`. -/
theorem hasDerivAt_linearDemand_advertising (ρ a b c p U q : ℝ) :
    HasDerivAt (fun u ↦ linearDemand ρ a b c p u q) (ρ * (a - b * p + c * q)) U :=
  (((hasDerivAt_id' U).const_mul ρ).mul_const (a - b * p + c * q)).congr_deriv (by ring)

/-- `linearDemand` is nondecreasing in `U` when `0 ≤ ρ` and `0 ≤ a - b p + c q`. -/
theorem linearDemand_monotone_advertising {ρ a b c p q : ℝ}
    (hρ : 0 ≤ ρ) (hdem : 0 ≤ a - b * p + c * q) :
    Monotone (fun U ↦ linearDemand ρ a b c p U q) := fun _ _ _ ↦ by
  simp only [linearDemand]; nlinarith [mul_nonneg hρ hdem]

/-- Partial derivative of `linearDemand` with respect to quality `q`. -/
theorem hasDerivAt_linearDemand_quality (ρ a b c p U q : ℝ) :
    HasDerivAt (fun x ↦ linearDemand ρ a b c p U x) (ρ * U * c) q :=
  ((((hasDerivAt_id' q).const_mul c).const_add (a - b * p)).const_mul (ρ * U)).congr_deriv
    (by ring)

/-- `linearDemand` is nondecreasing in `q` when `0 ≤ ρ, U, c`. -/
theorem linearDemand_monotone_quality {ρ a b c p U : ℝ} (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hc : 0 ≤ c) :
    Monotone (fun q ↦ linearDemand ρ a b c p U q) := fun _ _ _ ↦ by
  simp only [linearDemand]; nlinarith [mul_nonneg (mul_nonneg hρ hU) hc]

/-- Quadratic-in-price demand `D(p, U, q) = ρ U (a - b p ^ 2 + c q)`. -/
def quadraticPriceDemand (ρ a b c p U q : ℝ) : ℝ := ρ * U * (a - b * p ^ 2 + c * q)

/-- Partial derivative of `quadraticPriceDemand` with respect to price `p`. -/
theorem hasDerivAt_quadraticPriceDemand_price (ρ a b c p U q : ℝ) :
    HasDerivAt (fun x ↦ quadraticPriceDemand ρ a b c x U q) (-(2 * ρ * U * b * p)) p :=
  (((((hasDerivAt_id' p).pow 2).const_mul b).const_sub a).add_const (c * q)).const_mul (ρ * U)
    |>.congr_deriv (by norm_num; ring)

/-- `quadraticPriceDemand` is strictly decreasing in `p ∈ [0, ∞)` when `0 < ρ, U, b`. -/
theorem quadraticPriceDemand_strictAntiOn_price {ρ a b c U q : ℝ}
    (hρ : 0 < ρ) (hU : 0 < U) (hb : 0 < b) :
    StrictAntiOn (fun p ↦ quadraticPriceDemand ρ a b c p U q) (Ici 0) := fun p₁ hp₁ p₂ _ hp ↦ by
  have hsq : p₁ ^ 2 < p₂ ^ 2 := by nlinarith [mem_Ici.mp hp₁]
  simp only [quadraticPriceDemand]; nlinarith [mul_pos (mul_pos hρ hU) hb]

/-- `quadraticPriceDemand` is nondecreasing in `U` when `0 ≤ ρ` and `0 ≤ a - b p ^ 2 + c q`. -/
theorem quadraticPriceDemand_monotone_advertising {ρ a b c p q : ℝ}
    (hρ : 0 ≤ ρ) (hdem : 0 ≤ a - b * p ^ 2 + c * q) :
    Monotone (fun U ↦ quadraticPriceDemand ρ a b c p U q) := fun _ _ _ ↦ by
  simp only [quadraticPriceDemand]; nlinarith [mul_nonneg hρ hdem]

/-- `quadraticPriceDemand` is nondecreasing in `q` when `0 ≤ ρ, U, c`. -/
theorem quadraticPriceDemand_monotone_quality {ρ a b c p U : ℝ}
    (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hc : 0 ≤ c) :
    Monotone (fun q ↦ quadraticPriceDemand ρ a b c p U q) := fun _ _ _ ↦ by
  simp only [quadraticPriceDemand]; nlinarith [mul_nonneg (mul_nonneg hρ hU) hc]

/-- Quality evolution rate `K(s, q) = √s - δ q`. -/
noncomputable def qualityDynamics (δ s q : ℝ) : ℝ := Real.sqrt s - δ * q

/-- Partial derivative of `qualityDynamics` with respect to quality investment `s > 0`. -/
theorem hasDerivAt_qualityDynamics_invest (δ q : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ qualityDynamics δ r q) (1 / (2 * Real.sqrt s)) s :=
  (Real.hasDerivAt_sqrt hs.ne').sub_const (δ * q)

/-- `qualityDynamics` is strictly increasing in investment `s ∈ [0, ∞)`. -/
theorem qualityDynamics_strictMonoOn_invest (δ q : ℝ) :
    StrictMonoOn (fun s ↦ qualityDynamics δ s q) (Ici 0) := fun _ hs₁ _ _ hs ↦
  sub_lt_sub_right (Real.sqrt_lt_sqrt (mem_Ici.mp hs₁) hs) (δ * q)

/-- Partial derivative of `qualityDynamics` with respect to quality `q`. -/
theorem hasDerivAt_qualityDynamics_quality (δ s q : ℝ) :
    HasDerivAt (fun x ↦ qualityDynamics δ s x) (-δ) q :=
  (((hasDerivAt_id' q).const_mul δ).const_sub (Real.sqrt s)).congr_deriv (by ring)

/-- Production rate dynamics `S(I, P, p, U, q) = α D(p, U, q) - β I - γ P`. -/
def prodRateDynamics (α β γ ρ a b c I P p U q : ℝ) : ℝ :=
  α * linearDemand ρ a b c p U q - β * I - γ * P

/-- Partial derivative of `prodRateDynamics` with respect to inventory `I`. -/
theorem hasDerivAt_prodRateDynamics_inv (α β γ ρ a b c I P p U q : ℝ) :
    HasDerivAt (fun x ↦ prodRateDynamics α β γ ρ a b c x P p U q) (-β) I :=
  ((((hasDerivAt_id' I).const_mul β).const_sub (α * linearDemand ρ a b c p U q)).sub_const
    (γ * P)).congr_deriv (by ring)

/-- `prodRateDynamics` is strictly decreasing in inventory `I` when `0 < β`. -/
theorem prodRateDynamics_strictAnti_inv {α β γ ρ a b c P p U q : ℝ} (hβ : 0 < β) :
    StrictAnti (fun I ↦ prodRateDynamics α β γ ρ a b c I P p U q) := fun _ _ _ ↦ by
  simp only [prodRateDynamics]; nlinarith

/-- Partial derivative of `prodRateDynamics` with respect to production rate `P`. -/
theorem hasDerivAt_prodRateDynamics_prod (α β γ ρ a b c I P p U q : ℝ) :
    HasDerivAt (fun x ↦ prodRateDynamics α β γ ρ a b c I x p U q) (-γ) P :=
  (((hasDerivAt_id' P).const_mul γ).const_sub (α * linearDemand ρ a b c p U q - β * I)).congr_deriv
    (by ring)

end ParametersAndDynamics

/-! ### 2. State Domains, Constraint Sets, Target Sets, and Control Boxes -/

section DomainsAndBoxes

private lemma forall_finThree_iff (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma euclidean_nonneg_props {d : ℕ} :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} ∧
      interior {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} = {x | ∀ i, 0 < x i} := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} =
      e ⁻¹' Set.pi Set.univ fun _ ↦ Ici (0 : ℝ) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, Set.mem_univ_pi, mem_Ici]; rfl
  refine ⟨?_, heq ▸ (convex_pi fun _ _ ↦ convex_Ici 0).linear_preimage
      (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap, ?_⟩
  · rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} from by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  · rw [heq, ← e.preimage_interior, interior_pi_set finite_univ]
    ext x; simp only [mem_preimage, Set.mem_univ_pi, interior_Ici, mem_Ioi, mem_ofPred_eq]; rfl

private lemma euclidean_pi_Icc_props {d : ℕ} (l u : Fin d → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (l i) (u i)} ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (l i) (u i)} := by
  have heq1 : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (l i) (u i)} =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' Set.pi Set.univ fun i ↦ Icc (l i) (u i) := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, by ext i; rfl⟩,
      fun ⟨y, hy, hyx⟩ i ↦ hyx ▸ hy i (mem_univ i)⟩
  have heq2 : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (l i) (u i)} =
      EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.pi Set.univ fun i ↦ Icc (l i) (u i) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, Set.mem_univ_pi, mem_Icc]; rfl
  exact ⟨heq1 ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous,
    heq2 ▸ (convex_pi fun _ _ ↦ convex_Icc _ _).linear_preimage
      (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap⟩

private lemma finTwo_Icc_props (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} := by
  convert euclidean_pi_Icc_props ![a₀, a₁] ![b₀, b₁] using 3 <;> simp [Fin.forall_fin_two]

private lemma finThree_Icc_props (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ ∧ x 2 ∈ Icc a₂ b₂} ∧
      Convex ℝ {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ ∧ x 2 ∈ Icc a₂ b₂} := by
  have heq : {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ ∧ x 2 ∈ Icc a₂ b₂} =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Icc (![a₀, a₁, a₂] i) (![b₀, b₁, b₂] i)} := by
    ext x; simp only [mem_ofPred_eq]
    exact (forall_finThree_iff fun i ↦ x i ∈ Icc (![a₀, a₁, a₂] i) (![b₀, b₁, b₂] i)).symm
  rw [heq]; exact euclidean_pi_Icc_props _ _

/-- Nonnegative orthant `Ω = ℝ_+^2` for the short-term `(P, I)` dynamics. -/
def shortTermStateDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

@[simp, grind =]
theorem mem_shortTermStateDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shortTermStateDomain ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

private lemma shortTermStateDomain_eq_pi :
    shortTermStateDomain = {x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ x i} := by
  ext x; simp [Fin.forall_fin_two]

/-- `shortTermStateDomain` is closed. -/
theorem isClosed_shortTermStateDomain : IsClosed shortTermStateDomain :=
  shortTermStateDomain_eq_pi ▸ euclidean_nonneg_props.1
/-- `shortTermStateDomain` is convex. -/
theorem convex_shortTermStateDomain : Convex ℝ shortTermStateDomain :=
  shortTermStateDomain_eq_pi ▸ euclidean_nonneg_props.2.1
/-- `shortTermStateDomain` is nonempty. -/
theorem nonempty_shortTermStateDomain : shortTermStateDomain.Nonempty := ⟨0, le_rfl, le_rfl⟩
/-- Topological interior of `shortTermStateDomain` is `{x | 0 < x 0 ∧ 0 < x 1}`. -/
theorem interior_shortTermStateDomain_eq :
    interior shortTermStateDomain = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} := by
  rw [shortTermStateDomain_eq_pi, euclidean_nonneg_props.2.2]; ext x; simp [Fin.forall_fin_two]

/-- Short-term state constraint box `K̂ = [P_min, P_max] × [I_min, I_max]`. -/
def shortTermConstraintSet (S : ShortTermConstraints) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc S.prodMin S.prodMax ∧ x 1 ∈ Icc S.invMin S.invMax}

@[simp, grind =]
theorem mem_shortTermConstraintSet_iff {S : ShortTermConstraints} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shortTermConstraintSet S ↔
      x 0 ∈ Icc S.prodMin S.prodMax ∧ x 1 ∈ Icc S.invMin S.invMax := Iff.rfl

/-- `shortTermConstraintSet S` is compact. -/
theorem isCompact_shortTermConstraintSet (S : ShortTermConstraints) :
    IsCompact (shortTermConstraintSet S) := (finTwo_Icc_props _ _ _ _).1
/-- `shortTermConstraintSet S` is closed. -/
theorem isClosed_shortTermConstraintSet (S : ShortTermConstraints) :
    IsClosed (shortTermConstraintSet S) := (isCompact_shortTermConstraintSet S).isClosed
/-- `shortTermConstraintSet S` is convex. -/
theorem convex_shortTermConstraintSet (S : ShortTermConstraints) :
    Convex ℝ (shortTermConstraintSet S) := (finTwo_Icc_props _ _ _ _).2
/-- `shortTermConstraintSet S` is nonempty when `S.Valid`. -/
theorem nonempty_shortTermConstraintSet {S : ShortTermConstraints} (hS : S.Valid) :
    (shortTermConstraintSet S).Nonempty :=
  ⟨!₂[S.prodMin, S.invMin], ⟨le_rfl, hS.2.1.trans hS.2.2.1⟩,
    ⟨le_rfl, hS.2.2.2.2.1.trans hS.2.2.2.2.2⟩⟩
/-- Every valid `shortTermConstraintSet S` lies in `shortTermStateDomain`. -/
theorem shortTermConstraintSet_subset_domain {S : ShortTermConstraints} (hS : S.Valid) :
    shortTermConstraintSet S ⊆ shortTermStateDomain := fun _ hx ↦
  ⟨hS.1.trans hx.1.1, hS.2.2.2.1.trans hx.2.1⟩
/-- If `0 < S.prodMin` and `0 < S.invMin`, `shortTermConstraintSet S ⊆ interior ℝ_+^2`. -/
theorem shortTermConstraintSet_subset_interior_domain {S : ShortTermConstraints}
    (hp : 0 < S.prodMin) (hi : 0 < S.invMin) :
    shortTermConstraintSet S ⊆ interior shortTermStateDomain := by
  rw [interior_shortTermStateDomain_eq]
  exact fun _ hx ↦ ⟨hp.trans_le hx.1.1, hi.trans_le hx.2.1⟩

/-- Short-term target box `C = [P̃, P_max] × [Ĩ, I_max]`. -/
def shortTermTargetSet (S : ShortTermConstraints) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc S.prodTarget S.prodMax ∧ x 1 ∈ Icc S.invTarget S.invMax}

@[simp, grind =]
theorem mem_shortTermTargetSet_iff {S : ShortTermConstraints} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ shortTermTargetSet S ↔
      x 0 ∈ Icc S.prodTarget S.prodMax ∧ x 1 ∈ Icc S.invTarget S.invMax := Iff.rfl

/-- `shortTermTargetSet S` is compact. -/
theorem isCompact_shortTermTargetSet (S : ShortTermConstraints) :
    IsCompact (shortTermTargetSet S) := (finTwo_Icc_props _ _ _ _).1
/-- `shortTermTargetSet S` is closed. -/
theorem isClosed_shortTermTargetSet (S : ShortTermConstraints) :
    IsClosed (shortTermTargetSet S) := (isCompact_shortTermTargetSet S).isClosed
/-- `shortTermTargetSet S` is convex. -/
theorem convex_shortTermTargetSet (S : ShortTermConstraints) :
    Convex ℝ (shortTermTargetSet S) := (finTwo_Icc_props _ _ _ _).2
/-- `shortTermTargetSet S` is nonempty when `S.Valid`. -/
theorem nonempty_shortTermTargetSet {S : ShortTermConstraints} (hS : S.Valid) :
    (shortTermTargetSet S).Nonempty :=
  ⟨!₂[S.prodTarget, S.invTarget], ⟨le_rfl, hS.2.2.1⟩, ⟨le_rfl, hS.2.2.2.2.2⟩⟩
/-- For valid short-term constraints, `C ⊆ K̂`. -/
theorem shortTermTargetSet_subset_constraintSet {S : ShortTermConstraints} (hS : S.Valid) :
    shortTermTargetSet S ⊆ shortTermConstraintSet S := fun _ hx ↦
  ⟨⟨hS.2.1.trans hx.1.1, hx.1.2⟩, ⟨hS.2.2.2.2.1.trans hx.2.1, hx.2.2⟩⟩
/-- For valid short-term constraints, `C ⊆ shortTermStateDomain`. -/
theorem shortTermTargetSet_subset_domain {S : ShortTermConstraints} (hS : S.Valid) :
    shortTermTargetSet S ⊆ shortTermStateDomain :=
  (shortTermTargetSet_subset_constraintSet hS).trans (shortTermConstraintSet_subset_domain hS)

/-- Nonnegative orthant `Ω = ℝ_+^3` for the long-term `(P, q, I)` dynamics. -/
def longTermStateDomain : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}

@[simp, grind =]
theorem mem_longTermStateDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ longTermStateDomain ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := Iff.rfl

private lemma longTermStateDomain_eq_pi :
    longTermStateDomain = {x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 ≤ x i} := by
  ext x; simp only [mem_longTermStateDomain_iff, mem_ofPred_eq]
  exact (forall_finThree_iff fun i ↦ 0 ≤ x i).symm

/-- `longTermStateDomain` is closed. -/
theorem isClosed_longTermStateDomain : IsClosed longTermStateDomain :=
  longTermStateDomain_eq_pi ▸ euclidean_nonneg_props.1
/-- `longTermStateDomain` is convex. -/
theorem convex_longTermStateDomain : Convex ℝ longTermStateDomain :=
  longTermStateDomain_eq_pi ▸ euclidean_nonneg_props.2.1
/-- `longTermStateDomain` is nonempty. -/
theorem nonempty_longTermStateDomain : longTermStateDomain.Nonempty := ⟨0, le_rfl, le_rfl, le_rfl⟩
/-- Topological interior of `longTermStateDomain` is the strictly positive orthant. -/
theorem interior_longTermStateDomain_eq :
    interior longTermStateDomain =
      {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2} := by
  rw [longTermStateDomain_eq_pi, euclidean_nonneg_props.2.2]
  ext x; simp only [mem_ofPred_eq]; exact forall_finThree_iff _

/-- Long-term state constraint box `K = [P_min, P_max] × [q_min, q_max] × [I_min, I_max]`. -/
def longTermConstraintSet (L : LongTermConstraints) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc L.prodMin L.prodMax ∧ x 1 ∈ Icc L.qualMin L.qualMax ∧
    x 2 ∈ Icc L.invMin L.invMax}

@[simp, grind =]
theorem mem_longTermConstraintSet_iff {L : LongTermConstraints} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ longTermConstraintSet L ↔
      x 0 ∈ Icc L.prodMin L.prodMax ∧ x 1 ∈ Icc L.qualMin L.qualMax ∧
        x 2 ∈ Icc L.invMin L.invMax := Iff.rfl

/-- `longTermConstraintSet L` is compact. -/
theorem isCompact_longTermConstraintSet (L : LongTermConstraints) :
    IsCompact (longTermConstraintSet L) := (finThree_Icc_props _ _ _ _ _ _).1
/-- `longTermConstraintSet L` is closed. -/
theorem isClosed_longTermConstraintSet (L : LongTermConstraints) :
    IsClosed (longTermConstraintSet L) := (isCompact_longTermConstraintSet L).isClosed
/-- `longTermConstraintSet L` is convex. -/
theorem convex_longTermConstraintSet (L : LongTermConstraints) :
    Convex ℝ (longTermConstraintSet L) := (finThree_Icc_props _ _ _ _ _ _).2
/-- `longTermConstraintSet L` is nonempty when `L.Valid`. -/
theorem nonempty_longTermConstraintSet {L : LongTermConstraints} (hL : L.Valid) :
    (longTermConstraintSet L).Nonempty := by
  rcases hL with ⟨_, hp1, hp2, hp3, _, hq1, hq2, hq3, _, hi1, hi2, hi3⟩
  exact ⟨!₂[L.prodMin, L.qualMin, L.invMin], ⟨le_rfl, hp1.trans (hp2.trans hp3)⟩,
    ⟨le_rfl, hq1.trans (hq2.trans hq3)⟩, ⟨le_rfl, hi1.trans (hi2.trans hi3)⟩⟩
/-- Every valid `longTermConstraintSet L` lies in `longTermStateDomain`. -/
theorem longTermConstraintSet_subset_domain {L : LongTermConstraints} (hL : L.Valid) :
    longTermConstraintSet L ⊆ longTermStateDomain := by
  rcases hL with ⟨hp0, _, _, _, hq0, _, _, _, hi0, _, _, _⟩
  exact fun _ hx ↦ ⟨hp0.trans hx.1.1, hq0.trans hx.2.1.1, hi0.trans hx.2.2.1⟩
/-- If `0 < L.prodMin, L.qualMin, L.invMin`, `longTermConstraintSet L ⊆ interior ℝ_+^3`. -/
theorem longTermConstraintSet_subset_interior_domain {L : LongTermConstraints}
    (hp : 0 < L.prodMin) (hq : 0 < L.qualMin) (hi : 0 < L.invMin) :
    longTermConstraintSet L ⊆ interior longTermStateDomain := by
  rw [interior_longTermStateDomain_eq]
  exact fun _ hx ↦ ⟨hp.trans_le hx.1.1, hq.trans_le hx.2.1.1, hi.trans_le hx.2.2.1⟩

/-- Long-term target set `C'`. -/
def longTermTargetSet (L : LongTermConstraints) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc L.prodTargetMin L.prodTargetMax ∧
    x 1 ∈ Icc L.qualTargetMin L.qualTargetMax ∧ x 2 ∈ Icc L.invTargetMin L.invTargetMax}

@[simp, grind =]
theorem mem_longTermTargetSet_iff {L : LongTermConstraints} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ longTermTargetSet L ↔
      x 0 ∈ Icc L.prodTargetMin L.prodTargetMax ∧ x 1 ∈ Icc L.qualTargetMin L.qualTargetMax ∧
        x 2 ∈ Icc L.invTargetMin L.invTargetMax := Iff.rfl

/-- `longTermTargetSet L` is compact. -/
theorem isCompact_longTermTargetSet (L : LongTermConstraints) : IsCompact (longTermTargetSet L) :=
  (finThree_Icc_props _ _ _ _ _ _).1
/-- `longTermTargetSet L` is closed. -/
theorem isClosed_longTermTargetSet (L : LongTermConstraints) : IsClosed (longTermTargetSet L) :=
  (isCompact_longTermTargetSet L).isClosed
/-- `longTermTargetSet L` is convex. -/
theorem convex_longTermTargetSet (L : LongTermConstraints) : Convex ℝ (longTermTargetSet L) :=
  (finThree_Icc_props _ _ _ _ _ _).2
/-- `longTermTargetSet L` is nonempty when `L.Valid`. -/
theorem nonempty_longTermTargetSet {L : LongTermConstraints} (hL : L.Valid) :
    (longTermTargetSet L).Nonempty := by
  rcases hL with ⟨_, _, hp2, _, _, _, hq2, _, _, _, hi2, _⟩
  exact ⟨!₂[L.prodTargetMin, L.qualTargetMin, L.invTargetMin], ⟨le_rfl, hp2⟩, ⟨le_rfl, hq2⟩,
    ⟨le_rfl, hi2⟩⟩
/-- For valid long-term constraints, `C' ⊆ K`. -/
theorem longTermTargetSet_subset_constraintSet {L : LongTermConstraints} (hL : L.Valid) :
    longTermTargetSet L ⊆ longTermConstraintSet L := by
  rcases hL with ⟨_, hp1, _, hp3, _, hq1, _, hq3, _, hi1, _, hi3⟩
  exact fun _ hx ↦ ⟨⟨hp1.trans hx.1.1, hx.1.2.trans hp3⟩,
    ⟨hq1.trans hx.2.1.1, hx.2.1.2.trans hq3⟩, ⟨hi1.trans hx.2.2.1, hx.2.2.2.trans hi3⟩⟩
/-- For valid long-term constraints, `C' ⊆ longTermStateDomain`. -/
theorem longTermTargetSet_subset_domain {L : LongTermConstraints} (hL : L.Valid) :
    longTermTargetSet L ⊆ longTermStateDomain :=
  (longTermTargetSet_subset_constraintSet hL).trans (longTermConstraintSet_subset_domain hL)

/-- Short-term control box `𝕌 = [p̲, p̄] × [0, Ū]`. -/
def shortTermControlBox (P : ProductionParameters) : Set (ℝ × ℝ) :=
  Icc P.pMin P.pMax ×ˢ Icc 0 P.uMax

@[simp, grind =]
theorem mem_shortTermControlBox_iff {P : ProductionParameters} {ω : ℝ × ℝ} :
    ω ∈ shortTermControlBox P ↔ ω.1 ∈ Icc P.pMin P.pMax ∧ ω.2 ∈ Icc 0 P.uMax := Iff.rfl

/-- `shortTermControlBox P` is compact. -/
theorem isCompact_shortTermControlBox (P : ProductionParameters) :
    IsCompact (shortTermControlBox P) := isCompact_Icc.prod isCompact_Icc
/-- `shortTermControlBox P` is closed. -/
theorem isClosed_shortTermControlBox (P : ProductionParameters) :
    IsClosed (shortTermControlBox P) := (isCompact_shortTermControlBox P).isClosed
/-- `shortTermControlBox P` is convex. -/
theorem convex_shortTermControlBox (P : ProductionParameters) : Convex ℝ (shortTermControlBox P) :=
  (convex_Icc _ _).prod (convex_Icc _ _)
/-- `shortTermControlBox P` is nonempty when `P.pMin ≤ P.pMax` and `0 ≤ P.uMax`. -/
theorem nonempty_shortTermControlBox {P : ProductionParameters}
    (hp : P.pMin ≤ P.pMax) (hu : 0 ≤ P.uMax) : (shortTermControlBox P).Nonempty :=
  ⟨(P.pMin, 0), ⟨le_rfl, hp⟩, ⟨le_rfl, hu⟩⟩

/-- Long-term control box `𝕍 = [p̲, p̄] × [0, s̄]`. -/
def longTermControlBox (P : ProductionParameters) (sbar : ℝ) : Set (ℝ × ℝ) :=
  Icc P.pMin P.pMax ×ˢ Icc 0 sbar

@[simp, grind =]
theorem mem_longTermControlBox_iff {P : ProductionParameters} {sbar : ℝ} {ω : ℝ × ℝ} :
    ω ∈ longTermControlBox P sbar ↔ ω.1 ∈ Icc P.pMin P.pMax ∧ ω.2 ∈ Icc 0 sbar := Iff.rfl

/-- `longTermControlBox P sbar` is compact. -/
theorem isCompact_longTermControlBox (P : ProductionParameters) (sbar : ℝ) :
    IsCompact (longTermControlBox P sbar) := isCompact_Icc.prod isCompact_Icc
/-- `longTermControlBox P sbar` is closed. -/
theorem isClosed_longTermControlBox (P : ProductionParameters) (sbar : ℝ) :
    IsClosed (longTermControlBox P sbar) := (isCompact_longTermControlBox P sbar).isClosed
/-- `longTermControlBox P sbar` is convex. -/
theorem convex_longTermControlBox (P : ProductionParameters) (sbar : ℝ) :
    Convex ℝ (longTermControlBox P sbar) := (convex_Icc _ _).prod (convex_Icc _ _)
/-- `longTermControlBox P sbar` is nonempty when `P.pMin ≤ P.pMax` and `0 ≤ sbar`. -/
theorem nonempty_longTermControlBox {P : ProductionParameters} {sbar : ℝ}
    (hp : P.pMin ≤ P.pMax) (hs : 0 ≤ sbar) : (longTermControlBox P sbar).Nonempty :=
  ⟨(P.pMin, 0), ⟨le_rfl, hp⟩, ⟨le_rfl, hs⟩⟩

/-- Full three-input control box `[p̲, p̄] × [0, Ū] × [0, s̄]`. -/
def fullControlBox (P : ProductionParameters) (sbar : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc P.pMin P.pMax ×ˢ (Icc 0 P.uMax ×ˢ Icc 0 sbar)

@[simp, grind =]
theorem mem_fullControlBox_iff {P : ProductionParameters} {sbar : ℝ} {ω : ℝ × ℝ × ℝ} :
    ω ∈ fullControlBox P sbar ↔
      ω.1 ∈ Icc P.pMin P.pMax ∧ ω.2.1 ∈ Icc 0 P.uMax ∧ ω.2.2 ∈ Icc 0 sbar := by
  simp only [fullControlBox, mem_prod, mem_Icc]

/-- `fullControlBox P sbar` is compact. -/
theorem isCompact_fullControlBox (P : ProductionParameters) (sbar : ℝ) :
    IsCompact (fullControlBox P sbar) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
/-- `fullControlBox P sbar` is convex. -/
theorem convex_fullControlBox (P : ProductionParameters) (sbar : ℝ) :
    Convex ℝ (fullControlBox P sbar) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
/-- `fullControlBox P sbar` is nonempty when `P.pMin ≤ P.pMax`, `0 ≤ P.uMax`, and `0 ≤ sbar`. -/
theorem nonempty_fullControlBox {P : ProductionParameters} {sbar : ℝ}
    (hp : P.pMin ≤ P.pMax) (hu : 0 ≤ P.uMax) (hs : 0 ≤ sbar) :
    (fullControlBox P sbar).Nonempty :=
  ⟨(P.pMin, 0, 0), ⟨le_rfl, hp⟩, ⟨le_rfl, hu⟩, ⟨le_rfl, hs⟩⟩

/-- Measurable control on `[a, b]` taking values a.e. in control box `S`. -/
def IsBoxControlOn (S : Set (ℝ × ℝ)) (a b : ℝ) (ω : ℝ → ℝ × ℝ) : Prop :=
  AEStronglyMeasurable ω (volume.restrict (Icc a b)) ∧ ∀ᵐ t ∂volume.restrict (Icc a b), ω t ∈ S

/-- Measurable control on `[0, ∞)` taking values in control box `S`. -/
def IsBoxControl (S : Set (ℝ × ℝ)) (ω : ℝ → ℝ × ℝ) : Prop :=
  Measurable ω ∧ ∀ t ∈ Ici (0 : ℝ), ω t ∈ S

/-- Admissible short-term measurable controls on `[a, b]`. -/
abbrev IsAdmissibleShortTermControlOn (P : ProductionParameters) : ℝ → ℝ → (ℝ → ℝ × ℝ) → Prop :=
  IsBoxControlOn (shortTermControlBox P)

/-- Admissible short-term measurable controls on `[0, ∞)`. -/
abbrev IsAdmissibleShortTermControl (P : ProductionParameters) : (ℝ → ℝ × ℝ) → Prop :=
  IsBoxControl (shortTermControlBox P)

/-- Admissible long-term measurable controls on `[a, b]`. -/
abbrev IsAdmissibleLongTermControlOn (P : ProductionParameters) (sbar : ℝ) :
    ℝ → ℝ → (ℝ → ℝ × ℝ) → Prop :=
  IsBoxControlOn (longTermControlBox P sbar)

/-- Admissible long-term measurable controls on `[0, ∞)`. -/
abbrev IsAdmissibleLongTermControl (P : ProductionParameters) (sbar : ℝ) : (ℝ → ℝ × ℝ) → Prop :=
  IsBoxControl (longTermControlBox P sbar)

/-- A global box control restricts to an admissible control on any `[a, b]` with `0 ≤ a`. -/
theorem IsBoxControl.on_Icc {S : Set (ℝ × ℝ)} {ω : ℝ → ℝ × ℝ} (hω : IsBoxControl S ω)
    {a b : ℝ} (ha : 0 ≤ a) : IsBoxControlOn S a b ω :=
  ⟨hω.1.aestronglyMeasurable, (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun _ ht ↦ hω.2 _ (ha.trans ht.1))⟩

/-- Restricting an admissible box control from `[a, b]` to `[a', b']`. -/
theorem IsBoxControlOn.mono_Icc {S : Set (ℝ × ℝ)} {a b a' b' : ℝ} {ω : ℝ → ℝ × ℝ}
    (hω : IsBoxControlOn S a b ω) (ha : a ≤ a') (hb : b' ≤ b) : IsBoxControlOn S a' b' ω :=
  ⟨hω.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hω.2⟩

/-- Constant controls inside `S` are globally admissible. -/
theorem isBoxControl_const {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hc : c ∈ S) :
    IsBoxControl S (fun _ ↦ c) := ⟨measurable_const, fun _ _ ↦ hc⟩

/-- Piecewise gluing of two global box controls at `τ`. -/
theorem isBoxControl_piecewise {S : Set (ℝ × ℝ)} (τ : ℝ) {ω₁ ω₂ : ℝ → ℝ × ℝ}
    (h₁ : IsBoxControl S ω₁) (h₂ : IsBoxControl S ω₂) :
    IsBoxControl S (fun t ↦ if t < τ then ω₁ t else ω₂ t) :=
  ⟨Measurable.ite measurableSet_Iio h₁.1 h₂.1, fun t ht ↦ by
    by_cases hlt : t < τ <;> simp [hlt, h₁.2 t ht, h₂.2 t ht]⟩

/-- Time-shifting a global box control by `h ≥ 0` preserves admissibility. -/
theorem isBoxControl_shift {S : Set (ℝ × ℝ)} {h : ℝ} (hh : 0 ≤ h) {ω : ℝ → ℝ × ℝ}
    (hω : IsBoxControl S ω) : IsBoxControl S (fun t ↦ ω (t + h)) :=
  ⟨hω.1.comp (measurable_id.add_const h), fun t ht ↦ hω.2 (t + h) (add_nonneg ht hh)⟩

/-- Gluing admissible box controls on `[t₀, t₁]` and `[t₁, t₂]` gives one on `[t₀, t₂]`. -/
theorem IsBoxControlOn.piecewise {S : Set (ℝ × ℝ)} {t₀ t₁ t₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ × ℝ}
    (h₁ : IsBoxControlOn S t₀ t₁ ω₁) (h₂ : IsBoxControlOn S t₁ t₂ ω₂) :
    IsBoxControlOn S t₀ t₂ (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) := by
  refine ⟨?_, ?_⟩
  · have heq : (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) = (Iio t₁).piecewise ω₁ ω₂ :=
      funext fun t ↦ by by_cases ht : t < t₁ <;> simp [Set.piecewise, ht]
    rw [heq, AEStronglyMeasurable.piecewise_iff measurableSet_Iio.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio.compl]
    exact ⟨h₁.1.mono_measure (Measure.restrict_mono
        (show Iio t₁ ∩ Icc t₀ t₂ ⊆ Icc t₀ t₁ from fun _ hx ↦ ⟨hx.2.1, hx.1.le⟩) le_rfl),
      h₂.1.mono_measure (Measure.restrict_mono
        (show (Iio t₁)ᶜ ∩ Icc t₀ t₂ ⊆ Icc t₁ t₂ from fun _ hx ↦ ⟨not_lt.mp hx.1, hx.2.2⟩) le_rfl)⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h₁.2,
      (ae_restrict_iff' measurableSet_Icc).mp h₂.2] with t ht₁ ht₂ ht
    by_cases hlt : t < t₁
    · simp only [hlt, ↓reduceIte]; exact ht₁ ⟨ht.1, hlt.le⟩
    · simp only [hlt, ↓reduceIte]; exact ht₂ ⟨not_lt.mp hlt, ht.2⟩

end DomainsAndBoxes

/-! ### 3. Vector Fields, Affine Structure, and Carathéodory ODE Trajectories -/

section VectorFieldsAndTrajectories

private lemma abs_linearDemand_le (ρ a b c pMin pMax p U q : ℝ)
    (hρ : 0 ≤ ρ) (hp : p ∈ Icc pMin pMax) :
    |linearDemand ρ a b c p U q| ≤
      ρ * |U| * max |a - b * pMin + c * q| |a - b * pMax + c * q| := by
  rw [linearDemand, abs_mul, abs_mul, abs_of_nonneg hρ]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (mul_nonneg hρ (abs_nonneg U))
  have h1 := abs_le.mp (le_max_left |a - b * pMin + c * q| |a - b * pMax + c * q|)
  have h2 := abs_le.mp (le_max_right |a - b * pMin + c * q| |a - b * pMax + c * q|)
  rcases le_total 0 b with hb | hb
  · exact ⟨by nlinarith [hp.2, h2.1], by nlinarith [hp.1, h1.2]⟩
  · exact ⟨by nlinarith [hp.1, h1.1], by nlinarith [hp.2, h2.2]⟩

private lemma sq_add_three_mul_le (a b c u₀ u₁ u₂ : ℝ) :
    (a * u₀ + b * u₁ + c * u₂) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) := by
  nlinarith [sq_nonneg (a * u₁ - b * u₀), sq_nonneg (a * u₂ - c * u₀), sq_nonneg (b * u₂ - c * u₁)]

/-- Short-term 2D vector field `f(X, ω)` for state `X = (P, I)` and control `ω = (p, U)`. -/
def shortTermField (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[P.α * linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q - P.β * x 1 - P.γ * x 0,
    x 0 - linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q - P.θ * x 1]

@[simp]
theorem shortTermField_apply_zero (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) :
    shortTermField P q x ω 0 =
      P.α * linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q - P.β * x 1 - P.γ * x 0 := rfl

@[simp]
theorem shortTermField_apply_one (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) :
    shortTermField P q x ω 1 = x 0 - linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q - P.θ * x 1 := rfl

/-- Joint continuity of `(x, ω) ↦ shortTermField P q x ω`. -/
theorem continuous_shortTermField (P : ProductionParameters) (q : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦ shortTermField P q p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hdem : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) ↦
      linearDemand P.ρ P.a P.b P.c p.2.1 p.2.2 q) := by unfold linearDemand; fun_prop
  fin_cases i
  · exact ((continuous_const.mul hdem).sub
      (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_fst))).sub
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_fst))
  · exact (((EuclideanSpace.proj 0).continuous.comp continuous_fst).sub hdem).sub
      (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_fst))

/-- True `2 × 2` linear state matrix `A = [[-γ, -β], [1, -θ]]` of the short-term dynamics. -/
def shortTermStateMatrix (P : ProductionParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-P.γ, -P.β], ![1, -P.θ]]

@[simp]
theorem shortTermStateMatrix_apply_zero_zero (P : ProductionParameters) :
    shortTermStateMatrix P 0 0 = -P.γ := rfl

@[simp]
theorem shortTermStateMatrix_apply_zero_one (P : ProductionParameters) :
    shortTermStateMatrix P 0 1 = -P.β := rfl

@[simp]
theorem shortTermStateMatrix_apply_one_zero (P : ProductionParameters) :
    shortTermStateMatrix P 1 0 = 1 := rfl

@[simp]
theorem shortTermStateMatrix_apply_one_one (P : ProductionParameters) :
    shortTermStateMatrix P 1 1 = -P.θ := rfl

/-- Control-dependent affine offset `f₀(ω)` in `shortTermField P q x ω = A x + f₀(ω)`. -/
def shortTermOffset (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[P.α * linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q, -linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q]

@[simp]
theorem shortTermOffset_apply_zero (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    shortTermOffset P q ω 0 = P.α * linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q := rfl

@[simp]
theorem shortTermOffset_apply_one (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    shortTermOffset P q ω 1 = -linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q := rfl

/-- Exact affine decomposition `shortTermField P q x ω = shortTermStateMatrix P *ᵥ x + f₀(ω)`. -/
theorem shortTermField_eq_mulVec_add (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) :
    shortTermField P q x ω =
      WithLp.toLp 2 (shortTermStateMatrix P *ᵥ x.ofLp) + shortTermOffset P q ω := by
  ext i; fin_cases i <;> simp [shortTermStateMatrix, dotProduct, Fin.sum_univ_two] <;> ring

/-- The velocity set `shortTermField P q x '' shortTermControlBox P` is convex for every `x`. -/
theorem convex_shortTermField_image (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ ((fun ω ↦ shortTermField P q x ω) '' shortTermControlBox P) := by
  let dFun : ℝ × ℝ → ℝ := fun ω ↦ linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q
  let base : EuclideanSpace ℝ (Fin 2) := !₂[-P.β * x 1 - P.γ * x 0, x 0 - P.θ * x 1]
  let dir : EuclideanSpace ℝ (Fin 2) := !₂[P.α, -1]
  have hdFun_conv : Convex ℝ (dFun '' shortTermControlBox P) :=
    ((convex_shortTermControlBox P).isPreconnected.image dFun
      (by unfold dFun linearDemand; fun_prop : Continuous dFun).continuousOn).convex
  have himg : (fun ω ↦ shortTermField P q x ω) '' shortTermControlBox P =
      (fun r : ℝ ↦ base + r • dir) '' (dFun '' shortTermControlBox P) := by
    ext v
    refine ⟨fun ⟨ω, hω, h⟩ ↦ ⟨dFun ω, ⟨ω, hω, rfl⟩,
        h ▸ by ext i; fin_cases i <;> simp [base, dir, dFun] <;> ring⟩,
      fun ⟨_, ⟨ω, hω, rfl⟩, h⟩ ↦
        ⟨ω, hω, h ▸ by ext i; fin_cases i <;> simp [base, dir, dFun] <;> ring⟩⟩
  rw [himg]; rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ a b ha hb hab
  refine ⟨a * r₁ + b * r₂, hdFun_conv hr₁ hr₂ ha hb hab, ?_⟩
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul,
    smul_smul, smul_smul, ← add_smul]

/-- Explicit Frobenius Lipschitz constant `√(γ² + β² + 1 + θ²)` for `shortTermField P q`. -/
noncomputable def shortTermFieldLip (P : ProductionParameters) : ℝ :=
  Real.sqrt (P.γ ^ 2 + P.β ^ 2 + 1 + P.θ ^ 2)

/-- Definitional unfolding of `shortTermFieldLip`. -/
theorem shortTermFieldLip_def (P : ProductionParameters) :
    shortTermFieldLip P = Real.sqrt (P.γ ^ 2 + P.β ^ 2 + 1 + P.θ ^ 2) := rfl

/-- `shortTermFieldLip P` is nonnegative. -/
theorem shortTermFieldLip_nonneg (P : ProductionParameters) : 0 ≤ shortTermFieldLip P :=
  Real.sqrt_nonneg _

/-- Spatial Lipschitz bound for `shortTermField P q · ω` uniformly in `ω`. -/
theorem norm_shortTermField_sub_le (P : ProductionParameters) (q : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) :
    ‖shortTermField P q x ω - shortTermField P q y ω‖ ≤ shortTermFieldLip P * ‖x - y‖ := by
  have hsq : ‖shortTermField P q x ω - shortTermField P q y ω‖ ^ 2 ≤
      (shortTermFieldLip P * ‖x - y‖) ^ 2 := by
    rw [mul_pow, shortTermFieldLip, Real.sq_sqrt (by positivity),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, shortTermField_apply_zero, shortTermField_apply_one]
    linarith [sq_nonneg (P.γ * (x 1 - y 1) - P.β * (x 0 - y 0)),
      sq_nonneg (P.θ * (x 0 - y 0) + (x 1 - y 1))]
  exact le_of_sq_le_sq hsq (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg _))

/-- Global Lipschitz continuity of `x ↦ shortTermField P q x ω` uniformly in `ω`. -/
theorem lipschitzWith_shortTermField (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    LipschitzWith (Real.toNNReal (shortTermFieldLip P)) (fun x ↦ shortTermField P q x ω) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (shortTermFieldLip_nonneg P)]
    exact norm_shortTermField_sub_le P q x y ω

/-- Restriction of `lipschitzWith_shortTermField` to `shortTermStateDomain = ℝ_+^2`. -/
theorem lipschitzOnWith_shortTermField_domain (P : ProductionParameters) (q : ℝ) (ω : ℝ × ℝ) :
    LipschitzOnWith (Real.toNNReal (shortTermFieldLip P))
      (fun x ↦ shortTermField P q x ω) shortTermStateDomain :=
  (lipschitzWith_shortTermField P q ω).lipschitzOnWith

/-- Uniform norm bound on `shortTermField P q 0 ω` for `ω ∈ shortTermControlBox P`. -/
noncomputable def shortTermFieldBound (P : ProductionParameters) (q : ℝ) : ℝ :=
  Real.sqrt (P.α ^ 2 + 1) *
    (P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|)

/-- Definitional unfolding of `shortTermFieldBound`. -/
theorem shortTermFieldBound_def (P : ProductionParameters) (q : ℝ) :
    shortTermFieldBound P q =
      Real.sqrt (P.α ^ 2 + 1) *
        (P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|) :=
  rfl

/-- `shortTermFieldBound P q` is nonnegative under `P.Nonneg`. -/
theorem shortTermFieldBound_nonneg {P : ProductionParameters} (hP : P.Nonneg) (q : ℝ) :
    0 ≤ shortTermFieldBound P q :=
  mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)
    (le_trans (abs_nonneg _) (le_max_left _ _)))

/-- Uniform origin bound on `shortTermField P q 0 ω` over `shortTermControlBox P`. -/
theorem norm_shortTermField_zero_le {P : ProductionParameters} (hP : P.Nonneg) (q : ℝ)
    {ω : ℝ × ℝ} (hω : ω ∈ shortTermControlBox P) :
    ‖shortTermField P q 0 ω‖ ≤ shortTermFieldBound P q := by
  have hD : |linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q| ≤
      P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q| := by
    have h0 := abs_linearDemand_le P.ρ P.a P.b P.c P.pMin P.pMax ω.1 ω.2 q hP.1 hω.1
    rw [abs_of_nonneg hω.2.1] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω.2.2 hP.1)
      (le_trans (abs_nonneg _) (le_max_left _ _)))
  have hsq : ‖shortTermField P q 0 ω‖ ^ 2 ≤ (shortTermFieldBound P q) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, shortTermFieldBound, mul_pow,
      Real.sq_sqrt (by positivity), shortTermField_apply_zero, shortTermField_apply_one]
    simp only [PiLp.zero_apply, mul_zero, sub_zero, zero_sub]
    rw [show (P.α * linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q) ^ 2 +
        (-linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q) ^ 2 =
        (P.α ^ 2 + 1) * |linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q| ^ 2 by rw [sq_abs]; ring]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rw [abs_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)
        (le_trans (abs_nonneg _) (le_max_left _ _)))]
      exact hD)) (by positivity)
  exact le_of_sq_le_sq hsq (shortTermFieldBound_nonneg hP q)

/-- Linear growth bound `‖shortTermField P q x ω‖ ≤ C_f + L ‖x‖` on `shortTermControlBox P`. -/
theorem norm_shortTermField_le {P : ProductionParameters} (hP : P.Nonneg) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) {ω : ℝ × ℝ} (hω : ω ∈ shortTermControlBox P) :
    ‖shortTermField P q x ω‖ ≤ shortTermFieldBound P q + shortTermFieldLip P * ‖x‖ := by
  have h0 := norm_add_le (shortTermField P q 0 ω) (shortTermField P q x ω - shortTermField P q 0 ω)
  rw [add_sub_cancel] at h0
  exact h0.trans (add_le_add (norm_shortTermField_zero_le hP q hω)
    (by simpa only [sub_zero] using norm_shortTermField_sub_le P q x 0 ω))

/-- Long-term 3D vector field `f(X, ω)` for state `X = (P, q, I)` and control `ω = (p, s)`. -/
noncomputable def longTermField (P : ProductionParameters) (U : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[P.α * linearDemand P.ρ P.a P.b P.c ω.1 U (x 1) - P.β * x 2 - P.γ * x 0,
    Real.sqrt ω.2 - P.δ * x 1,
    x 0 - linearDemand P.ρ P.a P.b P.c ω.1 U (x 1) - P.θ * x 2]

@[simp]
theorem longTermField_apply_zero (P : ProductionParameters) (U : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) :
    longTermField P U x ω 0 =
      P.α * linearDemand P.ρ P.a P.b P.c ω.1 U (x 1) - P.β * x 2 - P.γ * x 0 := rfl

@[simp]
theorem longTermField_apply_one (P : ProductionParameters) (U : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) :
    longTermField P U x ω 1 = Real.sqrt ω.2 - P.δ * x 1 := rfl

@[simp]
theorem longTermField_apply_two (P : ProductionParameters) (U : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) :
    longTermField P U x ω 2 = x 0 - linearDemand P.ρ P.a P.b P.c ω.1 U (x 1) - P.θ * x 2 := rfl

/-- Joint continuity of `(x, ω) ↦ longTermField P U x ω`. -/
theorem continuous_longTermField (P : ProductionParameters) (U : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ longTermField P U p.1 p.2) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hdem : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
      linearDemand P.ρ P.a P.b P.c p.2.1 U (p.1 1)) := by
    unfold linearDemand
    exact continuous_const.mul ((continuous_const.sub (continuous_const.mul
      (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_fst)))
  fin_cases i
  · exact ((continuous_const.mul hdem).sub
      (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_fst))).sub
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_fst))
  · exact (Real.continuous_sqrt.comp (continuous_snd.comp continuous_snd)).sub
      (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp continuous_fst))
  · exact (((EuclideanSpace.proj 0).continuous.comp continuous_fst).sub hdem).sub
      (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp continuous_fst))

/-- Explicit Frobenius Lipschitz constant for `longTermField P U` at fixed advertising `U`. -/
noncomputable def longTermFieldLip (P : ProductionParameters) (U : ℝ) : ℝ :=
  Real.sqrt ((P.γ ^ 2 + (P.α * P.ρ * U * P.c) ^ 2 + P.β ^ 2) + P.δ ^ 2 +
    (1 + (P.ρ * U * P.c) ^ 2 + P.θ ^ 2))

/-- Definitional unfolding of `longTermFieldLip`. -/
theorem longTermFieldLip_def (P : ProductionParameters) (U : ℝ) :
    longTermFieldLip P U =
      Real.sqrt ((P.γ ^ 2 + (P.α * P.ρ * U * P.c) ^ 2 + P.β ^ 2) + P.δ ^ 2 +
        (1 + (P.ρ * U * P.c) ^ 2 + P.θ ^ 2)) := rfl

/-- `longTermFieldLip P U` is nonnegative. -/
theorem longTermFieldLip_nonneg (P : ProductionParameters) (U : ℝ) :
    0 ≤ longTermFieldLip P U := Real.sqrt_nonneg _

/-- Spatial Lipschitz bound for `longTermField P U · ω` uniformly in `ω`. -/
theorem norm_longTermField_sub_le (P : ProductionParameters) (U : ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (ω : ℝ × ℝ) :
    ‖longTermField P U x ω - longTermField P U y ω‖ ≤ longTermFieldLip P U * ‖x - y‖ := by
  have hsq : ‖longTermField P U x ω - longTermField P U y ω‖ ^ 2 ≤
      (longTermFieldLip P U * ‖x - y‖) ^ 2 := by
    rw [mul_pow, longTermFieldLip, Real.sq_sqrt (by positivity),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [PiLp.sub_apply, longTermField_apply_zero, longTermField_apply_one,
      longTermField_apply_two, linearDemand]
    rw [show P.α * (P.ρ * U * (P.a - P.b * ω.1 + P.c * x 1)) - P.β * x 2 - P.γ * x 0 -
        (P.α * (P.ρ * U * (P.a - P.b * ω.1 + P.c * y 1)) - P.β * y 2 - P.γ * y 0) =
        (-P.γ) * (x 0 - y 0) + (P.α * P.ρ * U * P.c) * (x 1 - y 1) + (-P.β) * (x 2 - y 2) by ring,
      show (Real.sqrt ω.2 - P.δ * x 1) - (Real.sqrt ω.2 - P.δ * y 1) =
        0 * (x 0 - y 0) + (-P.δ) * (x 1 - y 1) + 0 * (x 2 - y 2) by ring,
      show x 0 - P.ρ * U * (P.a - P.b * ω.1 + P.c * x 1) - P.θ * x 2 -
        (y 0 - P.ρ * U * (P.a - P.b * ω.1 + P.c * y 1) - P.θ * y 2) =
        1 * (x 0 - y 0) + (-(P.ρ * U * P.c)) * (x 1 - y 1) + (-P.θ) * (x 2 - y 2) by ring]
    linarith [sq_add_three_mul_le (-P.γ) (P.α * P.ρ * U * P.c) (-P.β)
        (x 0 - y 0) (x 1 - y 1) (x 2 - y 2),
      sq_add_three_mul_le 0 (-P.δ) 0 (x 0 - y 0) (x 1 - y 1) (x 2 - y 2),
      sq_add_three_mul_le 1 (-(P.ρ * U * P.c)) (-P.θ) (x 0 - y 0) (x 1 - y 1) (x 2 - y 2)]
  exact le_of_sq_le_sq hsq (mul_nonneg (longTermFieldLip_nonneg P U) (norm_nonneg _))

/-- Global Lipschitz continuity of `x ↦ longTermField P U x ω` uniformly in `ω`. -/
theorem lipschitzWith_longTermField (P : ProductionParameters) (U : ℝ) (ω : ℝ × ℝ) :
    LipschitzWith (Real.toNNReal (longTermFieldLip P U)) (fun x ↦ longTermField P U x ω) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (longTermFieldLip_nonneg P U)]
    exact norm_longTermField_sub_le P U x y ω

/-- Uniform norm bound on `longTermField P U 0 ω` for `ω ∈ longTermControlBox P sbar`. -/
noncomputable def longTermFieldBound (P : ProductionParameters) (U sbar : ℝ) : ℝ :=
  Real.sqrt ((P.α ^ 2 + 1) *
      (P.ρ * |U| * max |P.a - P.b * P.pMin| |P.a - P.b * P.pMax|) ^ 2 + (Real.sqrt sbar) ^ 2)

/-- Definitional unfolding of `longTermFieldBound`. -/
theorem longTermFieldBound_def (P : ProductionParameters) (U sbar : ℝ) :
    longTermFieldBound P U sbar =
      Real.sqrt ((P.α ^ 2 + 1) *
          (P.ρ * |U| * max |P.a - P.b * P.pMin| |P.a - P.b * P.pMax|) ^ 2 +
        (Real.sqrt sbar) ^ 2) := rfl

/-- `longTermFieldBound P U sbar` is nonnegative. -/
theorem longTermFieldBound_nonneg (P : ProductionParameters) (U sbar : ℝ) :
    0 ≤ longTermFieldBound P U sbar := Real.sqrt_nonneg _

/-- Uniform origin bound on `longTermField P U 0 ω` over `longTermControlBox P sbar`. -/
theorem norm_longTermField_zero_le {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    {ω : ℝ × ℝ} (hω : ω ∈ longTermControlBox P sbar) :
    ‖longTermField P U 0 ω‖ ≤ longTermFieldBound P U sbar := by
  have hD : |linearDemand P.ρ P.a P.b P.c ω.1 U 0| ≤
      P.ρ * |U| * max |P.a - P.b * P.pMin| |P.a - P.b * P.pMax| := by
    simpa only [mul_zero, add_zero] using
      abs_linearDemand_le P.ρ P.a P.b P.c P.pMin P.pMax ω.1 U 0 hP.1 hω.1
  have hsq_s : (Real.sqrt ω.2) ^ 2 ≤ (Real.sqrt sbar) ^ 2 := by
    rw [Real.sq_sqrt hω.2.1, Real.sq_sqrt (hω.2.1.trans hω.2.2)]; exact hω.2.2
  have hsq : ‖longTermField P U 0 ω‖ ^ 2 ≤ (longTermFieldBound P U sbar) ^ 2 := by
    rw [longTermFieldBound, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, longTermField_apply_zero, longTermField_apply_one,
      longTermField_apply_two]
    simp only [PiLp.zero_apply, mul_zero, sub_zero, zero_sub]
    rw [show (P.α * linearDemand P.ρ P.a P.b P.c ω.1 U 0) ^ 2 + (Real.sqrt ω.2) ^ 2 +
        (-linearDemand P.ρ P.a P.b P.c ω.1 U 0) ^ 2 =
        (P.α ^ 2 + 1) * |linearDemand P.ρ P.a P.b P.c ω.1 U 0| ^ 2 + (Real.sqrt ω.2) ^ 2 by
        rw [sq_abs]; ring]
    have hD_sq : |linearDemand P.ρ P.a P.b P.c ω.1 U 0| ^ 2 ≤
        (P.ρ * |U| * max |P.a - P.b * P.pMin| |P.a - P.b * P.pMax|) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hP.1 (abs_nonneg U))
          (le_trans (abs_nonneg _) (le_max_left _ _)))]
        exact hD)
    linarith [mul_le_mul_of_nonneg_left hD_sq (by positivity : (0 : ℝ) ≤ P.α ^ 2 + 1)]
  exact le_of_sq_le_sq hsq (longTermFieldBound_nonneg P U sbar)

/-- Linear growth bound `‖longTermField P U x ω‖ ≤ C_f + L ‖x‖` on `longTermControlBox P sbar`. -/
theorem norm_longTermField_le {P : ProductionParameters} (hP : P.Nonneg) (U sbar : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) {ω : ℝ × ℝ} (hω : ω ∈ longTermControlBox P sbar) :
    ‖longTermField P U x ω‖ ≤ longTermFieldBound P U sbar + longTermFieldLip P U * ‖x‖ := by
  have h0 := norm_add_le (longTermField P U 0 ω) (longTermField P U x ω - longTermField P U 0 ω)
  rw [add_sub_cancel] at h0
  exact h0.trans (add_le_add (norm_longTermField_zero_le hP U sbar hω)
    (by simpa only [sub_zero] using norm_longTermField_sub_le P U x 0 ω))

private lemma isCaratheodoryLipschitzOn_of_field
    {E : Type*} [NormedAddCommGroup E]
    {F : E → (ℝ × ℝ) → E} {S : Set (ℝ × ℝ)} {L C : ℝ} {a b : ℝ} {ω : ℝ → ℝ × ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hF_cont : Continuous (fun p : E × (ℝ × ℝ) ↦ F p.1 p.2))
    (hF_lip : ∀ x y w, ‖F x w - F y w‖ ≤ L * ‖x - y‖)
    (hF_zero : ∀ w ∈ S, ‖F 0 w‖ ≤ C) (hω : IsBoxControlOn S a b ω) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ F x (ω t)) a b (fun _ ↦ L) := by
  have hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ F x (ω t)) (volume.restrict (Icc a b)) :=
    fun x ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hω.1
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL, hmeas, ?_,
    Eventually.of_forall fun t x y ↦ hF_lip x y (ω t)⟩
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' (hmeas 0) ?_
  filter_upwards [hω.2] with t ht
  exact (Real.norm_of_nonneg hC).symm ▸ hF_zero (ω t) ht

/-- Controlled short-term vector field is $L^1$-Carathéodory-Lipschitz on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_shortTermField {P : ProductionParameters} (hP : P.Nonneg)
    (q : ℝ) {a b : ℝ} (hab : a ≤ b) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleShortTermControlOn P a b ω) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ shortTermField P q x (ω t)) a b
      (fun _ ↦ shortTermFieldLip P) :=
  isCaratheodoryLipschitzOn_of_field hab (shortTermFieldLip_nonneg P)
    (shortTermFieldBound_nonneg hP q) (continuous_shortTermField P q)
    (norm_shortTermField_sub_le P q) (fun _ hw ↦ norm_shortTermField_zero_le hP q hw) hω

/-- Controlled long-term vector field is $L^1$-Carathéodory-Lipschitz on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_longTermField {P : ProductionParameters} (hP : P.Nonneg)
    (U sbar : ℝ) {a b : ℝ} (hab : a ≤ b) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleLongTermControlOn P sbar a b ω) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ longTermField P U x (ω t)) a b
      (fun _ ↦ longTermFieldLip P U) :=
  isCaratheodoryLipschitzOn_of_field hab (longTermFieldLip_nonneg P U)
    (longTermFieldBound_nonneg P U sbar) (continuous_longTermField P U)
    (norm_longTermField_sub_le P U) (fun _ hw ↦ norm_longTermField_zero_le hP U sbar hw) hω

section ForwardSolHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma forwardSol_congr_ae {f₁ f₂ : ℝ → E → E} {a b : ℝ} {k₁ k₂ : ℝ → ℝ}
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ a b k₁)
    (hf₂ : ODE.IsCaratheodoryLipschitzOn f₂ a b k₂)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x, f₁ t x = f₂ t x) (y : E) :
    EqOn (hf₁.forwardSol y) (hf₂.forwardSol y) (Icc a b) := by
  refine hf₂.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hf₁.continuousOn_forwardSol y) fun t ht ↦ ?_
  have hint : (∫ s in a..t, f₁ s (hf₁.forwardSol y s)) = ∫ s in a..t, f₂ s (hf₁.forwardSol y s) :=
    intervalIntegral.integral_congr_ae <| by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
      exact hs ⟨(uIoc_of_le ht.1 ▸ hst).1.le, (uIoc_of_le ht.1 ▸ hst).2.trans ht.2⟩ _
  rw [← hint]; exact hf₁.forwardSol_eq_add_intervalIntegral y t ht

private lemma forwardSol_restrict_sub {f : ℝ → E → E} {t₀ T₁ T₂ : ℝ} {k : ℝ → ℝ}
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f t₀ T₁ k)
    (hf₂ : ODE.IsCaratheodoryLipschitzOn f t₀ T₂ k) (hT₁₂ : T₁ ≤ T₂) (y : E) :
    EqOn (hf₁.forwardSol y) (hf₂.forwardSol y) (Icc t₀ T₁) :=
  (hf₁.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf₂.continuousOn_forwardSol y).mono (Icc_subset_Icc_right hT₁₂))
    (fun r hr ↦ hf₂.forwardSol_eq_add_intervalIntegral y r ⟨hr.1, hr.2.trans hT₁₂⟩)).symm

private lemma forwardSol_concat_sub {f : ℝ → E → E} {t₀ T t₁ t₂ : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f t₀ T k) (hfsub : ODE.IsCaratheodoryLipschitzOn f t₁ t₂ k)
    (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) (y : E) :
    EqOn (hfsub.forwardSol (hf.forwardSol y t₁)) (hf.forwardSol y) (Icc t₁ t₂) := by
  have hint := hf.integrableOn_comp (hf.continuousOn_forwardSol y)
  refine (hfsub.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf.continuousOn_forwardSol y).mono (Icc_subset_Icc ht₀₁ ht₂T)) fun r hr ↦ ?_).symm
  rw [hf.forwardSol_eq_add_intervalIntegral y r ⟨ht₀₁.trans hr.1, hr.2.trans ht₂T⟩,
    hf.forwardSol_eq_add_intervalIntegral y t₁ ⟨ht₀₁, ht₁₂.trans ht₂T⟩,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁).mpr
        (hint.mono_set (Icc_subset_Icc le_rfl (ht₁₂.trans ht₂T))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hint.mono_set (Icc_subset_Icc ht₀₁ (hr.2.trans ht₂T))))]
  abel

private lemma forwardSol_piecewise_box (F : E → (ℝ × ℝ) → E) {S : Set (ℝ × ℝ)} {k : ℝ → ℝ}
    (hF : ∀ {a b} {ω}, a ≤ b → IsBoxControlOn S a b ω →
      ODE.IsCaratheodoryLipschitzOn (fun t x ↦ F x (ω t)) a b k)
    {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) {ω₁ ω₂ : ℝ → ℝ × ℝ}
    (hω₁ : IsBoxControlOn S t₀ t₁ ω₁) (hω₂ : IsBoxControlOn S t₁ t₂ ω₂) (y : E) :
    let hω := hω₁.piecewise hω₂
    EqOn ((hF (ht₀₁.trans ht₁₂) hω).forwardSol y) ((hF ht₀₁ hω₁).forwardSol y) (Icc t₀ t₁) ∧
      EqOn ((hF (ht₀₁.trans ht₁₂) hω).forwardSol y)
        ((hF ht₁₂ hω₂).forwardSol ((hF ht₀₁ hω₁).forwardSol y t₁)) (Icc t₁ t₂) := by
  intro hω
  have hae₁ : (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) =ᵐ[volume.restrict (Icc t₀ t₁)] ω₁ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ t₁ by simp [ae_iff, measure_singleton]] with t hnt ht
    simp [lt_of_le_of_ne ht.2 hnt]
  have hae₂ : (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) =ᵐ[volume.restrict (Icc t₁ t₂)] ω₂ := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun _ ht ↦ by simp [not_lt.mpr ht.1]
  have hf := hF (ht₀₁.trans ht₁₂) hω
  have hf₁' := hF ht₀₁ (hω.mono_Icc le_rfl ht₁₂)
  have hf₂' := hF ht₁₂ (hω.mono_Icc ht₀₁ le_rfl)
  have hleft : EqOn (hf.forwardSol y) ((hF ht₀₁ hω₁).forwardSol y) (Icc t₀ t₁) := fun s hs ↦ by
    rw [← forwardSol_restrict_sub hf₁' hf ht₁₂ y hs]
    exact forwardSol_congr_ae hf₁' (hF ht₀₁ hω₁)
      (by filter_upwards [hae₁] with t ht x; rw [ht]) y hs
  refine ⟨hleft, fun s hs ↦ ?_⟩
  rw [← forwardSol_concat_sub hf hf₂' ht₀₁ ht₁₂ le_rfl y hs, hleft ⟨ht₀₁, le_rfl⟩]
  exact forwardSol_congr_ae hf₂' (hF ht₁₂ hω₂)
    (by filter_upwards [hae₂] with t ht x; rw [ht]) _ hs

private lemma forwardSol_const_lip_norm_sub_le {f : ℝ → E → E} {t₀ T L : ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f t₀ T (fun _ ↦ L)) (y y' : E) :
    ∀ s ∈ Icc t₀ T, ‖hf.forwardSol y s - hf.forwardSol y' s‖ ≤
      Real.exp (L * (s - t₀)) * ‖y - y'‖ := fun s hs ↦ by
  have h := ODE.norm_sub_le_of_eq_add_intervalIntegral hf (hf.continuousOn_forwardSol y)
    (hf.continuousOn_forwardSol y') (hf.integrableOn_comp (hf.continuousOn_forwardSol y'))
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral y r hr)
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral y' r hr)
    s hs
  simpa only [hf.forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t₀) L,
    mul_comm ‖y - y'‖] using h

private lemma forwardSol_const_lip_disp_le {f : ℝ → E → E} {t₀ T L C : ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f t₀ T (fun _ ↦ L))
    (hbound : ∀ᵐ r ∂volume.restrict (Icc t₀ T), ‖f r 0‖ ≤ C) (y : E) :
    ∀ s ∈ Icc t₀ T, ‖hf.forwardSol y s - y‖ ≤
      (C + L * ‖y‖) * Real.exp (L * (s - t₀)) * (s - t₀) := fun s hs ↦ by
  have h := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ (0 : E))
    (x₂ := fun _ ↦ y) hf (hf.continuousOn_forwardSol y) continuousOn_const integrableOn_zero
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral y r hr)
    (fun _ _ ↦ by simp only [intervalIntegral.integral_zero, add_zero]) s hs
  have hint : IntervalIntegrable (fun r ↦ ‖f r y - 0‖) volume t₀ s := by
    simp only [sub_zero]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((hf.integrableOn_comp continuousOn_const).norm.mono_measure
        (Measure.restrict_mono (Icc_subset_Icc le_rfl hs.2) le_rfl))
  have hf_le : (∫ r in t₀..s, ‖f r y - 0‖) ≤ (C + L * ‖y‖) * (s - t₀) := by
    calc ∫ r in t₀..s, ‖f r y - 0‖
      _ ≤ ∫ _ in t₀..s, (C + L * ‖y‖) := by
          refine intervalIntegral.integral_mono_ae_restrict hs.1 hint intervalIntegrable_const ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hbound,
            (ae_restrict_iff' measurableSet_Icc).mp hf.ae_lipschitz] with r hrC hrlip hrs
          have hrT : r ∈ Icc t₀ T := ⟨hrs.1, hrs.2.trans hs.2⟩
          have hl : ‖f r y - f r 0‖ ≤ L * ‖y‖ := by simpa only [sub_zero] using hrlip hrT y 0
          have htri : ‖f r y - 0‖ ≤ ‖f r y - f r 0‖ + ‖f r 0‖ := by
            simpa only [sub_zero, sub_add_cancel] using norm_add_le (f r y - f r 0) (f r 0)
          linarith [hl, hrC hrT]
      _ = (C + L * ‖y‖) * (s - t₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h1 : ‖hf.forwardSol y s - y‖ ≤ (∫ r in t₀..s, ‖f r y - 0‖) * Real.exp (L * (s - t₀)) := by
    simpa only [hf.forwardSol_initial, sub_self, norm_zero, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t₀) L] using h
  calc ‖hf.forwardSol y s - y‖
    _ ≤ (∫ r in t₀..s, ‖f r y - 0‖) * Real.exp (L * (s - t₀)) := h1
    _ ≤ (C + L * ‖y‖) * (s - t₀) * Real.exp (L * (s - t₀)) :=
        mul_le_mul_of_nonneg_right hf_le (Real.exp_nonneg _)
    _ = (C + L * ‖y‖) * Real.exp (L * (s - t₀)) * (s - t₀) := by ring

end ForwardSolHelpers

section ShortTermTraj

variable (P : ProductionParameters) (hP : P.Nonneg) (q : ℝ)

section

variable (t₀ T : ℝ) (ht₀T : t₀ ≤ T) (ω : ℝ → ℝ × ℝ)
  (hω : IsAdmissibleShortTermControlOn P t₀ T ω)

/-- Unique Carathéodory trajectory `X_y^ω` of the short-term 2D system on `[t₀, T]`. -/
noncomputable def shortTermTraj (y : EuclideanSpace ℝ (Fin 2)) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).forwardSol y

@[simp]
theorem shortTermTraj_initial (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermTraj P hP q t₀ T ht₀T ω hω y t₀ = y :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).forwardSol_initial y

/-- Continuity of `shortTermTraj` on `[t₀, T]`. -/
theorem continuousOn_shortTermTraj (y : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (shortTermTraj P hP q t₀ T ht₀T ω hω y) (Icc t₀ T) :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).continuousOn_forwardSol y

/-- Absolute continuity of `shortTermTraj` on `[t₀, T]`. -/
theorem absolutelyContinuousOnInterval_shortTermTraj (y : EuclideanSpace ℝ (Fin 2)) :
    AbsolutelyContinuousOnInterval (shortTermTraj P hP q t₀ T ht₀T ω hω y) t₀ T :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).absolutelyContinuousOnInterval_forwardSol
    y

/-- Integral equation satisfied by `shortTermTraj` on `[t₀, T]`. -/
theorem shortTermTraj_eq_add_intervalIntegral (y : EuclideanSpace ℝ (Fin 2)) :
    ∀ s ∈ Icc t₀ T, shortTermTraj P hP q t₀ T ht₀T ω hω y s =
      y + ∫ r in t₀..s, shortTermField P q (shortTermTraj P hP q t₀ T ht₀T ω hω y r) (ω r) :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).forwardSol_eq_add_intervalIntegral y

/-- Almost-everywhere ODE satisfied by `shortTermTraj` on `[t₀, T]`. -/
theorem ae_hasDerivAt_shortTermTraj (y : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt (shortTermTraj P hP q t₀ T ht₀T ω hω y)
      (shortTermField P q (shortTermTraj P hP q t₀ T ht₀T ω hω y t) (ω t)) t :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).ae_hasDerivAt_forwardSol y

/-- Spatial Grönwall Lipschitz dependence of `shortTermTraj` on initial state `y`. -/
theorem norm_shortTermTraj_sub_le (y y' : EuclideanSpace ℝ (Fin 2)) :
    ∀ s ∈ Icc t₀ T,
      ‖shortTermTraj P hP q t₀ T ht₀T ω hω y s - shortTermTraj P hP q t₀ T ht₀T ω hω y' s‖ ≤
        Real.exp (shortTermFieldLip P * (s - t₀)) * ‖y - y'‖ :=
  forwardSol_const_lip_norm_sub_le (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω) y y'

/-- Displacement bound for `shortTermTraj` on `[t₀, T]`. -/
theorem norm_shortTermTraj_sub_initial_le (y : EuclideanSpace ℝ (Fin 2)) :
    ∀ s ∈ Icc t₀ T, ‖shortTermTraj P hP q t₀ T ht₀T ω hω y s - y‖ ≤
      (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
        Real.exp (shortTermFieldLip P * (s - t₀)) * (s - t₀) :=
  forwardSol_const_lip_disp_le (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω)
    (by filter_upwards [hω.2] with t ht; exact norm_shortTermField_zero_le hP q ht) y

/-- Uniqueness of continuous integral solutions of the short-term ODE on `[t₀, T]`. -/
theorem eqOn_shortTermTraj {y : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ContinuousOn x (Icc t₀ T))
    (hsol : ∀ s ∈ Icc t₀ T, x s = y + ∫ r in t₀..s, shortTermField P q (x r) (ω r)) :
    EqOn x (shortTermTraj P hP q t₀ T ht₀T ω hω y) (Icc t₀ T) :=
  (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω).eqOn_forwardSol_of_eq_add_intervalIntegral
    hx hsol

end

/-- Agreement of short-term trajectories under controls equal a.e. on `[t₀, T]`. -/
theorem shortTermTraj_congr_control (t₀ T : ℝ) (ht₀T : t₀ ≤ T) {ω₁ ω₂ : ℝ → ℝ × ℝ}
    (hω₁ : IsAdmissibleShortTermControlOn P t₀ T ω₁)
    (hω₂ : IsAdmissibleShortTermControlOn P t₀ T ω₂)
    (hae : ω₁ =ᵐ[volume.restrict (Icc t₀ T)] ω₂) (y : EuclideanSpace ℝ (Fin 2)) :
    EqOn (shortTermTraj P hP q t₀ T ht₀T ω₁ hω₁ y)
      (shortTermTraj P hP q t₀ T ht₀T ω₂ hω₂ y) (Icc t₀ T) :=
  forwardSol_congr_ae (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω₁)
    (isCaratheodoryLipschitzOn_shortTermField hP q ht₀T hω₂)
    (by filter_upwards [hae] with t ht x; rw [ht]) y

/-- Restriction compatibility for `shortTermTraj` when `t₀ ≤ T₁ ≤ T₂`. -/
theorem shortTermTraj_restrict (t₀ T₁ T₂ : ℝ) (ht₀₁ : t₀ ≤ T₁) (ht₁₂ : T₁ ≤ T₂)
    (ω : ℝ → ℝ × ℝ) (hω₂ : IsAdmissibleShortTermControlOn P t₀ T₂ ω)
    (y : EuclideanSpace ℝ (Fin 2)) :
    EqOn (shortTermTraj P hP q t₀ T₁ ht₀₁ ω (hω₂.mono_Icc le_rfl ht₁₂) y)
      (shortTermTraj P hP q t₀ T₂ (ht₀₁.trans ht₁₂) ω hω₂ y) (Icc t₀ T₁) :=
  forwardSol_restrict_sub (isCaratheodoryLipschitzOn_shortTermField hP q ht₀₁
      (hω₂.mono_Icc le_rfl ht₁₂))
    (isCaratheodoryLipschitzOn_shortTermField hP q (ht₀₁.trans ht₁₂) hω₂) ht₁₂ y

/-- Semigroup concatenation of `shortTermTraj` on `[t₁, t₂] ⊆ [t₀, T]`. -/
theorem shortTermTraj_concat (t₀ t₁ t₂ T : ℝ) (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleShortTermControlOn P t₀ T ω)
    (y : EuclideanSpace ℝ (Fin 2)) :
    EqOn (shortTermTraj P hP q t₁ t₂ ht₁₂ ω (hω.mono_Icc ht₀₁ ht₂T)
        (shortTermTraj P hP q t₀ T (ht₀₁.trans (ht₁₂.trans ht₂T)) ω hω y t₁))
      (shortTermTraj P hP q t₀ T (ht₀₁.trans (ht₁₂.trans ht₂T)) ω hω y) (Icc t₁ t₂) :=
  forwardSol_concat_sub
    (isCaratheodoryLipschitzOn_shortTermField hP q (ht₀₁.trans (ht₁₂.trans ht₂T)) hω)
    (isCaratheodoryLipschitzOn_shortTermField hP q ht₁₂ (hω.mono_Icc ht₀₁ ht₂T)) ht₀₁ ht₁₂ ht₂T y

/-- Piecewise trajectory gluing for admissible short-term controls on `[t₀, t₁]` and `[t₁, t₂]`. -/
theorem shortTermTraj_piecewise (t₀ t₁ t₂ : ℝ) (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {ω₁ ω₂ : ℝ → ℝ × ℝ} (hω₁ : IsAdmissibleShortTermControlOn P t₀ t₁ ω₁)
    (hω₂ : IsAdmissibleShortTermControlOn P t₁ t₂ ω₂) (y : EuclideanSpace ℝ (Fin 2)) :
    EqOn (shortTermTraj P hP q t₀ t₂ (ht₀₁.trans ht₁₂)
        (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) (hω₁.piecewise hω₂) y)
      (shortTermTraj P hP q t₀ t₁ ht₀₁ ω₁ hω₁ y) (Icc t₀ t₁) ∧
    EqOn (shortTermTraj P hP q t₀ t₂ (ht₀₁.trans ht₁₂)
        (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) (hω₁.piecewise hω₂) y)
      (shortTermTraj P hP q t₁ t₂ ht₁₂ ω₂ hω₂
        (shortTermTraj P hP q t₀ t₁ ht₀₁ ω₁ hω₁ y t₁)) (Icc t₁ t₂) :=
  forwardSol_piecewise_box (shortTermField P q)
    (fun hab h ↦ isCaratheodoryLipschitzOn_shortTermField hP q hab h) ht₀₁ ht₁₂ hω₁ hω₂ y

end ShortTermTraj

section LongTermTraj

variable (P : ProductionParameters) (hP : P.Nonneg) (U sbar : ℝ)

section

variable (t₀ T : ℝ) (ht₀T : t₀ ≤ T) (ω : ℝ → ℝ × ℝ)
  (hω : IsAdmissibleLongTermControlOn P sbar t₀ T ω)

/-- Unique Carathéodory trajectory `X_y^ω` of the long-term 3D system on `[t₀, T]`. -/
noncomputable def longTermTraj (y : EuclideanSpace ℝ (Fin 3)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω).forwardSol y

@[simp]
theorem longTermTraj_initial (y : EuclideanSpace ℝ (Fin 3)) :
    longTermTraj P hP U sbar t₀ T ht₀T ω hω y t₀ = y :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω).forwardSol_initial y

/-- Continuity of `longTermTraj` on `[t₀, T]`. -/
theorem continuousOn_longTermTraj (y : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (longTermTraj P hP U sbar t₀ T ht₀T ω hω y) (Icc t₀ T) :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω).continuousOn_forwardSol y

/-- Absolute continuity of `longTermTraj` on `[t₀, T]`. -/
theorem absolutelyContinuousOnInterval_longTermTraj (y : EuclideanSpace ℝ (Fin 3)) :
    AbsolutelyContinuousOnInterval (longTermTraj P hP U sbar t₀ T ht₀T ω hω y) t₀ T :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T
    hω).absolutelyContinuousOnInterval_forwardSol y

/-- Integral equation satisfied by `longTermTraj` on `[t₀, T]`. -/
theorem longTermTraj_eq_add_intervalIntegral (y : EuclideanSpace ℝ (Fin 3)) :
    ∀ s ∈ Icc t₀ T, longTermTraj P hP U sbar t₀ T ht₀T ω hω y s =
      y + ∫ r in t₀..s, longTermField P U (longTermTraj P hP U sbar t₀ T ht₀T ω hω y r) (ω r) :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω).forwardSol_eq_add_intervalIntegral y

/-- Almost-everywhere ODE satisfied by `longTermTraj` on `[t₀, T]`. -/
theorem ae_hasDerivAt_longTermTraj (y : EuclideanSpace ℝ (Fin 3)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T), HasDerivAt (longTermTraj P hP U sbar t₀ T ht₀T ω hω y)
      (longTermField P U (longTermTraj P hP U sbar t₀ T ht₀T ω hω y t) (ω t)) t :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω).ae_hasDerivAt_forwardSol y

/-- Spatial Grönwall Lipschitz dependence of `longTermTraj` on initial state `y`. -/
theorem norm_longTermTraj_sub_le (y y' : EuclideanSpace ℝ (Fin 3)) :
    ∀ s ∈ Icc t₀ T,
      ‖longTermTraj P hP U sbar t₀ T ht₀T ω hω y s -
          longTermTraj P hP U sbar t₀ T ht₀T ω hω y' s‖ ≤
        Real.exp (longTermFieldLip P U * (s - t₀)) * ‖y - y'‖ :=
  forwardSol_const_lip_norm_sub_le (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω) y y'

/-- Displacement bound for `longTermTraj` on `[t₀, T]`. -/
theorem norm_longTermTraj_sub_initial_le (y : EuclideanSpace ℝ (Fin 3)) :
    ∀ s ∈ Icc t₀ T, ‖longTermTraj P hP U sbar t₀ T ht₀T ω hω y s - y‖ ≤
      (longTermFieldBound P U sbar + longTermFieldLip P U * ‖y‖) *
        Real.exp (longTermFieldLip P U * (s - t₀)) * (s - t₀) :=
  forwardSol_const_lip_disp_le (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω)
    (by filter_upwards [hω.2] with t ht; exact norm_longTermField_zero_le hP U sbar ht) y

/-- Uniqueness of continuous integral solutions of the long-term ODE on `[t₀, T]`. -/
theorem eqOn_longTermTraj {y : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ContinuousOn x (Icc t₀ T))
    (hsol : ∀ s ∈ Icc t₀ T, x s = y + ∫ r in t₀..s, longTermField P U (x r) (ω r)) :
    EqOn x (longTermTraj P hP U sbar t₀ T ht₀T ω hω y) (Icc t₀ T) :=
  (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T
    hω).eqOn_forwardSol_of_eq_add_intervalIntegral hx hsol

end

/-- Agreement of long-term trajectories under controls equal a.e. on `[t₀, T]`. -/
theorem longTermTraj_congr_control (t₀ T : ℝ) (ht₀T : t₀ ≤ T) {ω₁ ω₂ : ℝ → ℝ × ℝ}
    (hω₁ : IsAdmissibleLongTermControlOn P sbar t₀ T ω₁)
    (hω₂ : IsAdmissibleLongTermControlOn P sbar t₀ T ω₂)
    (hae : ω₁ =ᵐ[volume.restrict (Icc t₀ T)] ω₂) (y : EuclideanSpace ℝ (Fin 3)) :
    EqOn (longTermTraj P hP U sbar t₀ T ht₀T ω₁ hω₁ y)
      (longTermTraj P hP U sbar t₀ T ht₀T ω₂ hω₂ y) (Icc t₀ T) :=
  forwardSol_congr_ae (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω₁)
    (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀T hω₂)
    (by filter_upwards [hae] with t ht x; rw [ht]) y

/-- Restriction compatibility for `longTermTraj` when `t₀ ≤ T₁ ≤ T₂`. -/
theorem longTermTraj_restrict (t₀ T₁ T₂ : ℝ) (ht₀₁ : t₀ ≤ T₁) (ht₁₂ : T₁ ≤ T₂)
    (ω : ℝ → ℝ × ℝ) (hω₂ : IsAdmissibleLongTermControlOn P sbar t₀ T₂ ω)
    (y : EuclideanSpace ℝ (Fin 3)) :
    EqOn (longTermTraj P hP U sbar t₀ T₁ ht₀₁ ω (hω₂.mono_Icc le_rfl ht₁₂) y)
      (longTermTraj P hP U sbar t₀ T₂ (ht₀₁.trans ht₁₂) ω hω₂ y) (Icc t₀ T₁) :=
  forwardSol_restrict_sub (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₀₁
      (hω₂.mono_Icc le_rfl ht₁₂))
    (isCaratheodoryLipschitzOn_longTermField hP U sbar (ht₀₁.trans ht₁₂) hω₂) ht₁₂ y

/-- Semigroup concatenation of `longTermTraj` on `[t₁, t₂] ⊆ [t₀, T]`. -/
theorem longTermTraj_concat (t₀ t₁ t₂ T : ℝ) (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleLongTermControlOn P sbar t₀ T ω)
    (y : EuclideanSpace ℝ (Fin 3)) :
    EqOn (longTermTraj P hP U sbar t₁ t₂ ht₁₂ ω (hω.mono_Icc ht₀₁ ht₂T)
        (longTermTraj P hP U sbar t₀ T (ht₀₁.trans (ht₁₂.trans ht₂T)) ω hω y t₁))
      (longTermTraj P hP U sbar t₀ T (ht₀₁.trans (ht₁₂.trans ht₂T)) ω hω y) (Icc t₁ t₂) :=
  forwardSol_concat_sub
    (isCaratheodoryLipschitzOn_longTermField hP U sbar (ht₀₁.trans (ht₁₂.trans ht₂T)) hω)
    (isCaratheodoryLipschitzOn_longTermField hP U sbar ht₁₂ (hω.mono_Icc ht₀₁ ht₂T))
    ht₀₁ ht₁₂ ht₂T y

/-- Piecewise trajectory gluing for admissible long-term controls on `[t₀, t₁]` and `[t₁, t₂]`. -/
theorem longTermTraj_piecewise (t₀ t₁ t₂ : ℝ) (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {ω₁ ω₂ : ℝ → ℝ × ℝ} (hω₁ : IsAdmissibleLongTermControlOn P sbar t₀ t₁ ω₁)
    (hω₂ : IsAdmissibleLongTermControlOn P sbar t₁ t₂ ω₂) (y : EuclideanSpace ℝ (Fin 3)) :
    EqOn (longTermTraj P hP U sbar t₀ t₂ (ht₀₁.trans ht₁₂)
        (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) (hω₁.piecewise hω₂) y)
      (longTermTraj P hP U sbar t₀ t₁ ht₀₁ ω₁ hω₁ y) (Icc t₀ t₁) ∧
    EqOn (longTermTraj P hP U sbar t₀ t₂ (ht₀₁.trans ht₁₂)
        (fun t ↦ if t < t₁ then ω₁ t else ω₂ t) (hω₁.piecewise hω₂) y)
      (longTermTraj P hP U sbar t₁ t₂ ht₁₂ ω₂ hω₂
        (longTermTraj P hP U sbar t₀ t₁ ht₀₁ ω₁ hω₁ y t₁)) (Icc t₁ t₂) :=
  forwardSol_piecewise_box (longTermField P U)
    (fun hab h ↦ isCaratheodoryLipschitzOn_longTermField hP U sbar hab h) ht₀₁ ht₁₂ hω₁ hω₂ y

end LongTermTraj

end VectorFieldsAndTrajectories

end Papers.arxiv_2509_12205

end

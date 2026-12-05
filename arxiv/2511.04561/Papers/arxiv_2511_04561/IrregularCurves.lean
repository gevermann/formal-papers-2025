module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2511_04561.Jets
public import Papers.arxiv_2511_04561.MobiusAction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples

import Mathlib.Tactic.LinearCombination

/-!
# Rational Irregular Curves and Open Moduli Space of PV Connections (`Section 3.2`)

Formalization of Section 3.2 (`\label{secirrcurv}`) and Proposition 3.6 (`\label{openmod}`):
rational irregular curves `(ℙ¹, D, J)` (Definition 3.3), the `PGL₂(ℂ)` action (Remark 3.5),
signature-`(1, 2, 1, 1)` rational irregular curves and their moduli space
`M ≅ ℂˣ × (ℂ \ {0, 1})` (Remark 3.4), global bundle automorphisms `Aut(O ⊕ O(2))` on `ℙ¹`,
strict uniqueness of the Diarra–Loray normal form under holomorphic gauge equivalence on
`O ⊕ O(2)`, and Proposition 3.6 (`\label{openmod}`) identifying the open locus of generic PV
connections with the trivial line bundle `M × ℂ` in Lean with standard axioms.

## Main declarations

- `IsValidJetAssignment`, `IrregularCurve`, `divisorPushforward`, `instMulActionPGLIrregularCurve`
- `RationalIrregularCurve41`, `RationalIrregularCurve41.divisor`,
  `RationalIrregularCurve41.toIrregularCurve`, `instMulActionPGLRationalIrregularCurve41`,
  `canonicalCurve41`, `rationalIrregularCurve41_moduli_equiv`
- `IsAutO0O2`, `autO0O2Subgroup`, `HolomorphicGaugeEquivO0O2`,
  `pvOmegaZero_holomorphicGaugeEquiv_iff`, `GenericPVConnectionModuli`,
  `openmodEquiv`, `openmodEquivCurve`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 3.2 (`\label{secirrcurv}`, lines 768–794):
    - Definition 3.3: `IsValidJetAssignment`, `IrregularCurve`.
    - Remarks 3.4–3.5 (`\label{ossautirr}`): `RationalIrregularCurve41`,
      `instMulActionPGLIrregularCurve`, `instMulActionPGLRationalIrregularCurve41`,
      `canonicalCurve41`, `rationalIrregularCurve41_moduli_equiv`.
    - Proposition 3.6 (`\label{openmod}`, lines 789–794): `IsAutO0O2`, `autO0O2Subgroup`,
      `HolomorphicGaugeEquivO0O2`, `pvOmegaZero_holomorphicGaugeEquiv_iff`,
      `GenericPVConnectionModuli`, `openmodEquiv`, `openmodEquivCurve`.

## Formalization notes

None.
-/

public section

open Complex Filter Function Matrix Polynomial Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-- Predicate ensuring that a jet assignment `J` over `D.support` maps each `p ∈ D.support` to a
jet whose base projection is `p`. -/
def IsValidJetAssignment (D : OnePoint ℂ →₀ ℕ)
    (J : ∀ p ∈ D.support, RJetOnP1 (D p - 1)) : Prop :=
  ∀ (p : OnePoint ℂ) (hp : p ∈ D.support), (J p hp).basePoint = p

theorem isValidJetAssignment_def (D : OnePoint ℂ →₀ ℕ)
    (J : ∀ p ∈ D.support, RJetOnP1 (D p - 1)) :
    IsValidJetAssignment D J ↔
      ∀ (p : OnePoint ℂ) (hp : p ∈ D.support), (J p hp).basePoint = p := by rfl

/-- **Definition 3.3 (Rational irregular curve).** A pair `(D, J)` on `ℙ¹ = OnePoint ℂ`
consisting of an effective divisor `D = ∑ a_i [p_i] : OnePoint ℂ →₀ ℕ` and an assignment `J`
mapping each `p ∈ D.support` to a `(D(p) - 1)`-jet over `p`. -/
structure IrregularCurve where
  /-- Effective divisor `D = ∑ a_i [p_i]` supported on the marked points of `ℙ¹`. -/
  divisor : OnePoint ℂ →₀ ℕ
  /-- Jet assignment `p ↦ J(p) ∈ J^{D(p)-1}(ℝ₀, ℙ¹)` for `p ∈ D.support`. -/
  jets : ∀ p ∈ divisor.support, RJetOnP1 (divisor p - 1)
  /-- Compatibility ensuring `J(p)` projects onto `p`. -/
  valid : IsValidJetAssignment divisor jets

@[ext]
theorem IrregularCurve.ext {c₁ c₂ : IrregularCurve}
    (hD : c₁.divisor = c₂.divisor)
    (hJ : ∀ (p : OnePoint ℂ) (hp₁ : p ∈ c₁.divisor.support) (hp₂ : p ∈ c₂.divisor.support),
      HEq (c₁.jets p hp₁) (c₂.jets p hp₂)) :
    c₁ = c₂ := by
  rcases c₁ with ⟨D₁, J₁, V₁⟩
  rcases c₂ with ⟨D₂, J₂, V₂⟩
  change D₁ = D₂ at hD
  subst hD
  congr
  funext p hp
  exact eq_of_heq (hJ p hp hp)

/-- Pushforward `φ_* D` of an effective divisor `D : OnePoint ℂ →₀ ℕ` by `φ ∈ PGL₂(ℂ)`. -/
noncomputable def divisorPushforward (φ : PGL(2, ℂ)) (D : OnePoint ℂ →₀ ℕ) :
    OnePoint ℂ →₀ ℕ :=
  Finsupp.equivMapDomain (MulAction.toPerm φ) D

@[simp]
theorem divisorPushforward_apply (φ : PGL(2, ℂ)) (D : OnePoint ℂ →₀ ℕ) (x : OnePoint ℂ) :
    divisorPushforward φ D x = D (φ⁻¹ • x) :=
  Finsupp.equivMapDomain_apply (MulAction.toPerm φ) D x

@[simp]
theorem divisorPushforward_single (φ : PGL(2, ℂ)) (p : OnePoint ℂ) (n : ℕ) :
    divisorPushforward φ (Finsupp.single p n) = Finsupp.single (φ • p) n :=
  Finsupp.equivMapDomain_single (MulAction.toPerm φ) p n

@[simp]
theorem divisorPushforward_add (φ : PGL(2, ℂ)) (D₁ D₂ : OnePoint ℂ →₀ ℕ) :
    divisorPushforward φ (D₁ + D₂) = divisorPushforward φ D₁ + divisorPushforward φ D₂ := by
  ext x
  simp

theorem mem_support_divisorPushforward (φ : PGL(2, ℂ)) (D : OnePoint ℂ →₀ ℕ)
    (x : OnePoint ℂ) :
    x ∈ (divisorPushforward φ D).support ↔ φ⁻¹ • x ∈ D.support := by
  simp only [Finsupp.mem_support_iff, divisorPushforward_apply]

/-- Scalar action of `Aut(ℙ¹) ≅ PGL₂(ℂ)` on rational irregular curves (Remark 3.5). -/
noncomputable instance instSMulPGLIrregularCurve : SMul PGL(2, ℂ) IrregularCurve where
  smul φ c :=
    { divisor := divisorPushforward φ c.divisor
      jets := fun x hx ↦
        cast (congrArg (fun n ↦ RJetOnP1 (n - 1)) (divisorPushforward_apply φ c.divisor x).symm)
          (φ • c.jets (φ⁻¹ • x) ((mem_support_divisorPushforward φ c.divisor x).mp hx))
      valid := by
        rw [isValidJetAssignment_def]
        intro x hx
        have hx' : φ⁻¹ • x ∈ c.divisor.support :=
          (mem_support_divisorPushforward φ c.divisor x).mp hx
        have hcast : ∀ {n m : ℕ} (h : n = m) (q : RJetOnP1 (n - 1)),
            (cast (congrArg (fun k ↦ RJetOnP1 (k - 1)) h) q).basePoint = q.basePoint := by
          rintro n m rfl q
          rfl
        have hcval : (c.jets (φ⁻¹ • x) hx').basePoint = φ⁻¹ • x :=
          (isValidJetAssignment_def _ _).mp c.valid (φ⁻¹ • x) hx'
        rw [hcast (divisorPushforward_apply φ c.divisor x).symm, basePoint_smul_rJet, hcval,
          smul_inv_smul] }

/-- **Remark 3.5 (Group action of `Aut(ℙ¹) ≅ PGL₂(ℂ)` on rational irregular curves).**
`φ • (D, J) = (φ_* D, φ_* J)` where `(φ_* J)(x) = φ • J(φ⁻¹ • x)`. -/
noncomputable instance instMulActionPGLIrregularCurve : MulAction PGL(2, ℂ) IrregularCurve where
  one_smul c := by
    apply IrregularCurve.ext
    · ext x
      change divisorPushforward 1 c.divisor x = c.divisor x
      simp
    · intro p hp₁ hp₂
      have hL : ((1 : PGL(2, ℂ)) • c).jets p hp₁ ≍
          (1 : PGL(2, ℂ)) • c.jets ((1 : PGL(2, ℂ))⁻¹ • p)
            ((mem_support_divisorPushforward 1 c.divisor p).mp hp₁) :=
        cast_heq (congrArg (fun n ↦ RJetOnP1 (n - 1))
          (divisorPushforward_apply 1 c.divisor p).symm) _
      refine hL.trans ?_
      rw [one_smul]
      have h1 : (1 : PGL(2, ℂ))⁻¹ • p = p := by simp
      have hj : ∀ {x y : OnePoint ℂ} (hxy : x = y)
          (hx : x ∈ c.divisor.support) (hy : y ∈ c.divisor.support),
          HEq (c.jets x hx) (c.jets y hy) := by
        rintro x _ rfl _ _; rfl
      exact hj h1 _ _
  mul_smul φ ψ c := by
    apply IrregularCurve.ext
    · ext x
      change divisorPushforward (φ * ψ) c.divisor x =
        divisorPushforward φ (divisorPushforward ψ c.divisor) x
      simp [mul_smul]
    · intro p hp₁ hp₂
      have hL : ((φ * ψ) • c).jets p hp₁ ≍
          (φ * ψ) • c.jets ((φ * ψ)⁻¹ • p)
            ((mem_support_divisorPushforward (φ * ψ) c.divisor p).mp hp₁) :=
        cast_heq (congrArg (fun n ↦ RJetOnP1 (n - 1))
          (divisorPushforward_apply (φ * ψ) c.divisor p).symm) _
      have hR1 : (φ • (ψ • c)).jets p hp₂ ≍
          φ • (ψ • c).jets (φ⁻¹ • p)
            ((mem_support_divisorPushforward φ (ψ • c).divisor p).mp hp₂) :=
        cast_heq (congrArg (fun n ↦ RJetOnP1 (n - 1))
          (divisorPushforward_apply φ (ψ • c).divisor p).symm) _
      have hR2 : φ • (ψ • c).jets (φ⁻¹ • p)
            ((mem_support_divisorPushforward φ (ψ • c).divisor p).mp hp₂) ≍
          φ • (ψ • c.jets (ψ⁻¹ • (φ⁻¹ • p))
            ((mem_support_divisorPushforward ψ c.divisor (φ⁻¹ • p)).mp
              ((mem_support_divisorPushforward φ (ψ • c).divisor p).mp hp₂))) := by
        have hsm_cast : ∀ {n m : ℕ} (h : n = m) (q : RJetOnP1 n),
            HEq (φ • cast (congrArg RJetOnP1 h) q) (φ • q) := by
          rintro n m rfl q; rfl
        exact hsm_cast (congrArg (· - 1) (divisorPushforward_apply ψ c.divisor (φ⁻¹ • p)).symm) _
      refine hL.trans (HEq.trans ?_ (hR1.trans hR2).symm)
      rw [mul_smul]
      have hinv : (φ * ψ)⁻¹ • p = ψ⁻¹ • (φ⁻¹ • p) := by simp [mul_smul]
      have hj : ∀ {x y : OnePoint ℂ} (hxy : x = y)
          (hx : x ∈ c.divisor.support) (hy : y ∈ c.divisor.support),
          HEq (φ • (ψ • c.jets x hx)) (φ • (ψ • c.jets y hy)) := by
        rintro x _ rfl _ _; rfl
      exact hj hinv _ _

/-- **Remark 3.4 (Rational irregular curves of signature `(1, 2, 1, 1)`).**
Marked rational curve `(ℙ¹, D = [a] + 2[b] + [c] + [d], J)` with four pairwise distinct points
`a, b, c, d ∈ ℙ¹` and a nonzero first-order jet `(b, t)` at `b` (`0`-jets at `a, c, d`). -/
@[ext]
structure RationalIrregularCurve41 where
  /-- First simple marked point `a`. -/
  a : OnePoint ℂ
  /-- Double marked point `b` carrying the nonzero tangent vector. -/
  b : OnePoint ℂ
  /-- Second simple marked point `c`. -/
  c : OnePoint ℂ
  /-- Third simple marked point `d`. -/
  d : OnePoint ℂ
  /-- Distinctness `a ≠ b`. -/
  hab : a ≠ b
  /-- Distinctness `a ≠ c`. -/
  hac : a ≠ c
  /-- Distinctness `a ≠ d`. -/
  had : a ≠ d
  /-- Distinctness `b ≠ c`. -/
  hbc : b ≠ c
  /-- Distinctness `b ≠ d`. -/
  hbd : b ≠ d
  /-- Distinctness `c ≠ d`. -/
  hcd : c ≠ d
  /-- Nonzero tangent vector at `b` in `T_b ℙ¹ ≅ ℂ`. -/
  tangentAtB : ℂˣ

/-- Effective divisor `D = [a] + 2[b] + [c] + [d]` of a `RationalIrregularCurve41`. -/
noncomputable def RationalIrregularCurve41.divisor (C : RationalIrregularCurve41) :
    OnePoint ℂ →₀ ℕ :=
  Finsupp.single C.a 1 + Finsupp.single C.b 2 + Finsupp.single C.c 1 + Finsupp.single C.d 1

@[simp]
theorem RationalIrregularCurve41.divisor_apply_b (C : RationalIrregularCurve41) :
    C.divisor C.b = 2 := by
  simp [RationalIrregularCurve41.divisor, C.hab.symm, C.hbc, C.hbd]

@[simp]
theorem RationalIrregularCurve41.divisor_apply_a (C : RationalIrregularCurve41) :
    C.divisor C.a = 1 := by
  simp [RationalIrregularCurve41.divisor, C.hab, C.hac, C.had]

@[simp]
theorem RationalIrregularCurve41.divisor_apply_c (C : RationalIrregularCurve41) :
    C.divisor C.c = 1 := by
  simp [RationalIrregularCurve41.divisor, C.hac.symm, C.hbc.symm, C.hcd]

@[simp]
theorem RationalIrregularCurve41.divisor_apply_d (C : RationalIrregularCurve41) :
    C.divisor C.d = 1 := by
  simp [RationalIrregularCurve41.divisor, C.had.symm, C.hbd.symm, C.hcd.symm]

/-- Embedding of `RationalIrregularCurve41` into `IrregularCurve`. -/
noncomputable def RationalIrregularCurve41.toIrregularCurve
    (C : RationalIrregularCurve41) : IrregularCurve where
  divisor := C.divisor
  jets x hx :=
    @dite _ (x = C.b) (Classical.propDecidable _)
      (fun hxb ↦
        have hdiv2 : 1 = C.divisor x - 1 := congrArg (· - 1) (hxb ▸ C.divisor_apply_b).symm
        cast (congrArg RJetOnP1 hdiv2) (rJetOneAt C.b (C.tangentAtB : ℂ)))
      (fun hxb ↦
        have hdiv1 : C.divisor x = 1 := by
          by_cases hxa : x = C.a
          · rw [hxa, C.divisor_apply_a]
          · by_cases hxc : x = C.c
            · rw [hxc, C.divisor_apply_c]
            · by_cases hxd : x = C.d
              · rw [hxd, C.divisor_apply_d]
              · exfalso
                simp only [RationalIrregularCurve41.divisor, Finsupp.mem_support_iff,
                  Finsupp.coe_add, Pi.add_apply, ne_eq] at hx
                simp [Ne.symm hxa, Ne.symm hxb, Ne.symm hxc, Ne.symm hxd] at hx
        have hdiv : 0 = C.divisor x - 1 := congrArg (· - 1) hdiv1.symm
        cast (congrArg RJetOnP1 hdiv) (rJetZeroAt x))
  valid := by
    classical
    rw [isValidJetAssignment_def]
    intro x hx
    have hcast : ∀ {n m : ℕ} (h : n = m) (q : RJetOnP1 n),
        (cast (congrArg RJetOnP1 h) q).basePoint = q.basePoint := by
      rintro n m rfl q
      rfl
    dsimp only
    by_cases hxb : x = C.b
    · subst hxb
      simp only [↓reduceDIte]
      exact (hcast (congrArg (· - 1) C.divisor_apply_b.symm) _).trans (basePoint_rJetOneAt C.b _)
    · simp only [hxb, ↓reduceDIte]
      have hdiv1 : C.divisor x = 1 := by
        by_cases hxa : x = C.a
        · rw [hxa, C.divisor_apply_a]
        · by_cases hxc : x = C.c
          · rw [hxc, C.divisor_apply_c]
          · by_cases hxd : x = C.d
            · rw [hxd, C.divisor_apply_d]
            · exfalso
              simp only [RationalIrregularCurve41.divisor, Finsupp.mem_support_iff,
                Finsupp.coe_add, Pi.add_apply, ne_eq] at hx
              simp [Ne.symm hxa, Ne.symm hxb, Ne.symm hxc, Ne.symm hxd] at hx
      exact (hcast (congrArg (· - 1) hdiv1.symm) _).trans (basePoint_rJetZeroAt x)

/-- Action of `PGL₂(ℂ)` on `RationalIrregularCurve41`: Möbius action on `(a, b, c, d)` and
tangent action `Df(b)` on the nonzero tangent vector at `b`. -/
noncomputable instance instMulActionPGLRationalIrregularCurve41 :
    MulAction PGL(2, ℂ) RationalIrregularCurve41 where
  smul φ C :=
    { a := φ • C.a
      b := φ • C.b
      c := φ • C.c
      d := φ • C.d
      hab := fun h ↦ C.hab (MulAction.injective φ h)
      hac := fun h ↦ C.hac (MulAction.injective φ h)
      had := fun h ↦ C.had (MulAction.injective φ h)
      hbc := fun h ↦ C.hbc (MulAction.injective φ h)
      hbd := fun h ↦ C.hbd (MulAction.injective φ h)
      hcd := fun h ↦ C.hcd (MulAction.injective φ h)
      tangentAtB := Units.mk0
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) C.b (C.tangentAtB : ℂ))
        (by
          have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
              (fun x : OnePoint ℂ ↦ φ⁻¹ • x) (φ • C.b) :=
            (contMDiff_const_smul (n := ∞) φ⁻¹).mdifferentiableAt (by simp)
          have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) C.b :=
            (contMDiff_const_smul (n := ∞) φ).mdifferentiableAt (by simp)
          have hcomp : (fun x : OnePoint ℂ ↦ φ⁻¹ • x) ∘ (fun x : OnePoint ℂ ↦ φ • x) = id :=
            funext (inv_smul_smul φ)
          have hid : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ⁻¹ • x) (φ • C.b)).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) C.b) =
              ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) C.b) := by
            rw [← mfderiv_comp C.b h1 h2, hcomp, mfderiv_id]
          intro h0
          have hclm := congrArg
            (fun f : TangentSpace 𝓘(ℝ, ℂ) C.b →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) C.b ↦
              f (C.tangentAtB : ℂ)) hid
          have h0' :
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) C.b) (C.tangentAtB : ℂ) =
                (0 : TangentSpace 𝓘(ℝ, ℂ) (φ • C.b)) := h0
          change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ⁻¹ • x) (φ • C.b))
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) C.b) (C.tangentAtB : ℂ)) =
            (C.tangentAtB : ℂ) at hclm
          rw [h0', map_zero] at hclm
          exact C.tangentAtB.ne_zero hclm.symm) }
  one_smul C := by
    ext
    · exact one_smul _ _
    · exact one_smul _ _
    · exact one_smul _ _
    · exact one_smul _ _
    · have hid : (fun x : OnePoint ℂ ↦ (1 : PGL(2, ℂ)) • x) = id := funext (one_smul _)
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ (1 : PGL(2, ℂ)) • x) C.b
        (C.tangentAtB : ℂ) = (C.tangentAtB : ℂ)
      rw [hid, mfderiv_id]
      rfl
  mul_smul φ ψ C := by
    ext
    · exact mul_smul _ _ _
    · exact mul_smul _ _ _
    · exact mul_smul _ _ _
    · exact mul_smul _ _ _
    · have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) (ψ • C.b) :=
        (contMDiff_const_smul (n := ∞) φ).mdifferentiableAt (by simp)
      have hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ ψ • x) C.b :=
        (contMDiff_const_smul (n := ∞) ψ).mdifferentiableAt (by simp)
      have hcomp : (fun x : OnePoint ℂ ↦ (φ * ψ) • x) =
          (fun x : OnePoint ℂ ↦ φ • x) ∘ (fun x : OnePoint ℂ ↦ ψ • x) :=
        funext (mul_smul φ ψ)
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ (φ * ψ) • x) C.b
          (C.tangentAtB : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) (ψ • C.b)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ ψ • x) C.b (C.tangentAtB : ℂ))
      rw [hcomp, mfderiv_comp C.b hφ hψ]
      rfl

theorem RationalIrregularCurve41.toIrregularCurve_smul (φ : PGL(2, ℂ))
    (C : RationalIrregularCurve41) :
    (φ • C).toIrregularCurve = φ • C.toIrregularCurve := by
  classical
  apply IrregularCurve.ext
  · change (φ • C).divisor = divisorPushforward φ C.divisor
    change Finsupp.single (φ • C.a) 1 + Finsupp.single (φ • C.b) 2 +
        Finsupp.single (φ • C.c) 1 + Finsupp.single (φ • C.d) 1 =
      divisorPushforward φ
        (Finsupp.single C.a 1 + Finsupp.single C.b 2 +
          Finsupp.single C.c 1 + Finsupp.single C.d 1)
    simp only [divisorPushforward_add, divisorPushforward_single]
  · intro x hx₁ hx₂
    change (φ • C).toIrregularCurve.jets x hx₁ ≍
      cast (congrArg (fun n ↦ RJetOnP1 (n - 1))
          (divisorPushforward_apply φ C.toIrregularCurve.divisor x).symm)
        (φ • C.toIrregularCurve.jets (φ⁻¹ • x)
          ((mem_support_divisorPushforward φ C.toIrregularCurve.divisor x).mp hx₂))
    refine HEq.symm (HEq.trans (cast_heq _ _) ?_)
    have hsm_cast : ∀ {n m : ℕ} (h : n = m) (q : RJetOnP1 n),
        HEq (φ • cast (congrArg RJetOnP1 h) q) (φ • q) := by
      rintro n m rfl q
      rfl
    by_cases hxb : x = φ • C.b
    · subst hxb
      have hinvb : φ⁻¹ • (φ • C.b) = C.b := inv_smul_smul φ C.b
      have hx₂' : φ⁻¹ • (φ • C.b) ∈ C.divisor.support :=
        (mem_support_divisorPushforward φ C.divisor (φ • C.b)).mp hx₂
      have hj1 : (φ • C).toIrregularCurve.jets (φ • C.b) hx₁ ≍
          rJetOneAt (φ • C.b) ((φ • C).tangentAtB : ℂ) := by
        simp only [RationalIrregularCurve41.toIrregularCurve]
        have hself : φ • C.b = (φ • C).b := rfl
        simp only [hself, ↓reduceDIte]
        exact cast_heq _ _
      have hj2 : C.toIrregularCurve.jets (φ⁻¹ • (φ • C.b)) hx₂' ≍
          rJetOneAt C.b (C.tangentAtB : ℂ) := by
        simp only [RationalIrregularCurve41.toIrregularCurve, hinvb, ↓reduceDIte]
        exact cast_heq _ _
      have hsm_heq : φ • C.toIrregularCurve.jets (φ⁻¹ • (φ • C.b)) hx₂' ≍
          φ • rJetOneAt C.b (C.tangentAtB : ℂ) := by
        have hd : 1 = C.divisor (φ⁻¹ • (φ • C.b)) - 1 :=
          congrArg (· - 1) (hinvb ▸ C.divisor_apply_b).symm
        have hjeq : C.toIrregularCurve.jets (φ⁻¹ • (φ • C.b)) hx₂' =
            cast (congrArg RJetOnP1 hd) (rJetOneAt C.b (C.tangentAtB : ℂ)) :=
          eq_of_heq (hj2.trans (cast_heq (congrArg RJetOnP1 hd) _).symm)
        rw [hjeq]
        exact hsm_cast hd _
      refine hsm_heq.trans (HEq.trans (heq_of_eq ?_) hj1.symm)
      apply rJetOneEquivTangentBundle.injective
      rw [rJetOneEquivTangentBundle_rJetOneAt]
      refine Bundle.TotalSpace.ext ?_ ?_
      · rw [rJetOneEquivTangentBundle_proj, basePoint_smul_rJet, basePoint_rJetOneAt]
      · apply heq_of_eq
        rw [rJetOne_smul_snd, basePoint_rJetOneAt, rJetOneEquivTangentBundle_rJetOneAt]
        rfl
    · have hne_b : φ⁻¹ • x ≠ C.b := fun h ↦ hxb (by rw [← h, smul_inv_smul])
      have hx₂' : φ⁻¹ • x ∈ C.divisor.support :=
        (mem_support_divisorPushforward φ C.divisor x).mp hx₂
      have hj1 : (φ • C).toIrregularCurve.jets x hx₁ ≍ rJetZeroAt x := by
        simp only [RationalIrregularCurve41.toIrregularCurve]
        have hne : x ≠ (φ • C).b := hxb
        simp only [hne, ↓reduceDIte]
        exact cast_heq _ _
      have hj2 : C.toIrregularCurve.jets (φ⁻¹ • x) hx₂' ≍ rJetZeroAt (φ⁻¹ • x) := by
        simp only [RationalIrregularCurve41.toIrregularCurve, hne_b, ↓reduceDIte]
        exact cast_heq _ _
      have hdiv1 : C.divisor (φ⁻¹ • x) = 1 := by
        by_cases hxa : φ⁻¹ • x = C.a
        · rw [hxa, C.divisor_apply_a]
        · by_cases hxc : φ⁻¹ • x = C.c
          · rw [hxc, C.divisor_apply_c]
          · by_cases hxd : φ⁻¹ • x = C.d
            · rw [hxd, C.divisor_apply_d]
            · exfalso
              have hsupp := hx₂'
              simp only [RationalIrregularCurve41.divisor, Finsupp.mem_support_iff,
                Finsupp.coe_add, Pi.add_apply, ne_eq] at hsupp
              simp [Ne.symm hxa, Ne.symm hne_b, Ne.symm hxc, Ne.symm hxd] at hsupp
      have hdiv : 0 = C.divisor (φ⁻¹ • x) - 1 := congrArg (· - 1) hdiv1.symm
      have hsm_heq : φ • C.toIrregularCurve.jets (φ⁻¹ • x) hx₂' ≍
          φ • rJetZeroAt (φ⁻¹ • x) := by
        have hjeq : C.toIrregularCurve.jets (φ⁻¹ • x) hx₂' =
            cast (congrArg RJetOnP1 hdiv) (rJetZeroAt (φ⁻¹ • x)) :=
          eq_of_heq (hj2.trans (cast_heq (congrArg RJetOnP1 hdiv) _).symm)
        rw [hjeq]
        exact hsm_cast hdiv _
      refine hsm_heq.trans (HEq.trans (heq_of_eq ?_) hj1.symm)
      rw [smul_rJetZeroAt, smul_inv_smul]

/-- Canonical normal-form representative `(ℙ¹, [0] + 2[1] + [∞] + [q], (1, t))` of a rational
irregular curve of signature `(1, 2, 1, 1)`. -/
def canonicalCurve41 (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) : RationalIrregularCurve41 where
  a := ((0 : ℂ) : OnePoint ℂ)
  b := ((1 : ℂ) : OnePoint ℂ)
  c := (OnePoint.infty : OnePoint ℂ)
  d := ((q.1 : ℂ) : OnePoint ℂ)
  hab := by simp
  hac := OnePoint.coe_ne_infty 0
  had := fun h ↦ q.2.1 (OnePoint.coe_injective h).symm
  hbc := OnePoint.coe_ne_infty 1
  hbd := fun h ↦ q.2.2 (OnePoint.coe_injective h).symm
  hcd := (OnePoint.coe_ne_infty q.1).symm
  tangentAtB := t

theorem canonicalCurve41_divisor (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) :
    (canonicalCurve41 t q).toIrregularCurve.divisor =
      Finsupp.single ((0 : ℂ) : OnePoint ℂ) 1 +
      Finsupp.single ((1 : ℂ) : OnePoint ℂ) 2 +
      Finsupp.single (OnePoint.infty : OnePoint ℂ) 1 +
      Finsupp.single ((q.1 : ℂ) : OnePoint ℂ) 1 := by
  rfl

private theorem pgl_stabilizer_zero_one_infty {φ : PGL(2, ℂ)}
    (h0 : φ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : φ • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    (hinf : φ • (OnePoint.infty : OnePoint ℂ) = (OnePoint.infty : OnePoint ℂ)) : φ = 1 := by
  have hu := OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
    (by simp : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ))
    (OnePoint.coe_ne_infty 0)
    (OnePoint.coe_ne_infty 1)
  exact hu.unique ⟨h0, h1, hinf⟩ ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩

/-- **Remark 3.4 (Moduli space of rational irregular curves).** By sharp `3`-transitivity of
`PGL₂(ℂ)` on distinct triples `(a, b, c) ↦ (0, 1, ∞)` and the tangent action `t ↦ Df(1) • t`,
the `PGL₂(ℂ)`-quotient of `RationalIrregularCurve41` is canonically bijective to
`ModuliCurveM := ℂˣ × (ℂ \ {0, 1})`. -/
noncomputable def rationalIrregularCurve41_moduli_equiv :
    Quotient (MulAction.orbitRel PGL(2, ℂ) RationalIrregularCurve41) ≃ ModuliCurveM :=
  Equiv.symm
    { toFun := fun tq ↦ Quotient.mk'' (canonicalCurve41 tq.1 tq.2)
      invFun := Quotient.lift
        (fun C : RationalIrregularCurve41 ↦
          let φ := Classical.choose
            (OnePoint.exists_pgl_smul_eq_zero_one_infty C.hab C.hac C.hbc)
          have hφ := Classical.choose_spec
            (OnePoint.exists_pgl_smul_eq_zero_one_infty C.hab C.hac C.hbc)
          have hd_ne_inf : φ • C.d ≠ (OnePoint.infty : OnePoint ℂ) := by
            rw [← hφ.2.2]
            exact fun h ↦ C.hcd (MulAction.injective φ h).symm
          let q : ℂ := Classical.choose (OnePoint.ne_infty_iff_exists.mp hd_ne_inf)
          have hq : (q : OnePoint ℂ) = φ • C.d :=
            Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hd_ne_inf)
          have hq0 : q ≠ 0 := fun h0 ↦ C.had (MulAction.injective φ (by
            have hφa : φ • C.a = ((0 : ℂ) : OnePoint ℂ) := hφ.1
            change φ • C.a = φ • C.d
            rw [hφa, ← hq, h0]))
          have hq1 : q ≠ 1 := fun h1 ↦ C.hbd (MulAction.injective φ (by
            have hφb : φ • C.b = ((1 : ℂ) : OnePoint ℂ) := hφ.2.1
            change φ • C.b = φ • C.d
            rw [hφb, ← hq, h1]))
          ((φ • C).tangentAtB, ⟨q, hq0, hq1⟩))
        (by
          intro C₁ C₂ hrel
          obtain ⟨ψ, rfl⟩ := hrel
          set φ₁ := Classical.choose
            (OnePoint.exists_pgl_smul_eq_zero_one_infty
              (ψ • C₂).hab (ψ • C₂).hac (ψ • C₂).hbc)
          have hφ₁ := Classical.choose_spec
            (OnePoint.exists_pgl_smul_eq_zero_one_infty
              (ψ • C₂).hab (ψ • C₂).hac (ψ • C₂).hbc)
          set φ₂ := Classical.choose
            (OnePoint.exists_pgl_smul_eq_zero_one_infty C₂.hab C₂.hac C₂.hbc)
          have hφ₂ := Classical.choose_spec
            (OnePoint.exists_pgl_smul_eq_zero_one_infty C₂.hab C₂.hac C₂.hbc)
          have hstab : (φ₁ * ψ) * φ₂⁻¹ = 1 := by
            apply pgl_stabilizer_zero_one_infty
            · simp only [mul_smul]
              rw [inv_smul_eq_iff.mpr hφ₂.1.symm]
              exact hφ₁.1
            · simp only [mul_smul]
              rw [inv_smul_eq_iff.mpr hφ₂.2.1.symm]
              exact hφ₁.2.1
            · simp only [mul_smul]
              rw [inv_smul_eq_iff.mpr hφ₂.2.2.symm]
              exact hφ₁.2.2
          have hφ_eq : φ₁ * ψ = φ₂ := mul_inv_eq_one.mp hstab
          have hcurve_eq : φ₁ • (ψ • C₂) = φ₂ • C₂ := by
            rw [← mul_smul, hφ_eq]
          have hd1 : φ₁ • (ψ • C₂).d ≠ (OnePoint.infty : OnePoint ℂ) := by
            rw [← hφ₁.2.2]
            exact fun h ↦ (ψ • C₂).hcd (MulAction.injective φ₁ h).symm
          have hd2 : φ₂ • C₂.d ≠ (OnePoint.infty : OnePoint ℂ) := by
            rw [← hφ₂.2.2]
            exact fun h ↦ C₂.hcd (MulAction.injective φ₂ h).symm
          have hq1 := Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hd1)
          have hq2 := Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hd2)
          have hq_eq : Classical.choose (OnePoint.ne_infty_iff_exists.mp hd1) =
              Classical.choose (OnePoint.ne_infty_iff_exists.mp hd2) := by
            apply OnePoint.coe_injective
            rw [hq1, hq2]
            exact congrArg RationalIrregularCurve41.d hcurve_eq
          ext
          · exact congrArg (fun C : RationalIrregularCurve41 ↦ (C.tangentAtB : ℂ)) hcurve_eq
          · exact hq_eq)
      left_inv := by
        rintro ⟨t, q⟩
        change Quotient.lift _ _ (Quotient.mk'' (canonicalCurve41 t q)) = (t, q)
        dsimp only
        set C := canonicalCurve41 t q
        set φ := Classical.choose
          (OnePoint.exists_pgl_smul_eq_zero_one_infty C.hab C.hac C.hbc)
        have hφ := Classical.choose_spec
          (OnePoint.exists_pgl_smul_eq_zero_one_infty C.hab C.hac C.hbc)
        have hφ_one : φ = 1 := pgl_stabilizer_zero_one_infty hφ.1 hφ.2.1 hφ.2.2
        have hd_ne : φ • C.d ≠ (OnePoint.infty : OnePoint ℂ) := by
          rw [← hφ.2.2]
          exact fun h ↦ C.hcd (MulAction.injective φ h).symm
        have hq := Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hd_ne)
        have hq_eq : Classical.choose (OnePoint.ne_infty_iff_exists.mp hd_ne) = q.1 := by
          apply OnePoint.coe_injective
          rw [hq, hφ_one, one_smul]
          rfl
        have hC_eq : φ • C = C := by rw [hφ_one, one_smul]
        ext
        · exact congrArg (fun X : RationalIrregularCurve41 ↦ (X.tangentAtB : ℂ)) hC_eq
        · exact hq_eq
      right_inv := by
        refine Quotient.ind fun C ↦ ?_
        dsimp only
        set φ := Classical.choose
          (OnePoint.exists_pgl_smul_eq_zero_one_infty C.hab C.hac C.hbc)
        have hφ := Classical.choose_spec
          (OnePoint.exists_pgl_smul_eq_zero_one_infty C.hab C.hac C.hbc)
        have hd_ne : φ • C.d ≠ (OnePoint.infty : OnePoint ℂ) := by
          rw [← hφ.2.2]
          exact fun h ↦ C.hcd (MulAction.injective φ h).symm
        set q : ℂ := Classical.choose (OnePoint.ne_infty_iff_exists.mp hd_ne)
        have hq : (q : OnePoint ℂ) = φ • C.d :=
          Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hd_ne)
        have hq0 : q ≠ 0 := fun h0 ↦ C.had (MulAction.injective φ (by
          have hφa : φ • C.a = ((0 : ℂ) : OnePoint ℂ) := hφ.1
          change φ • C.a = φ • C.d
          rw [hφa, ← hq, h0]))
        have hq1 : q ≠ 1 := fun h1 ↦ C.hbd (MulAction.injective φ (by
          have hφb : φ • C.b = ((1 : ℂ) : OnePoint ℂ) := hφ.2.1
          change φ • C.b = φ • C.d
          rw [hφb, ← hq, h1]))
        have hcan : canonicalCurve41 (φ • C).tangentAtB ⟨q, hq0, hq1⟩ = φ • C := by
          ext
          · exact hφ.1.symm
          · exact hφ.2.1.symm
          · exact hφ.2.2.symm
          · exact hq
          · rfl
        change Quotient.mk'' (canonicalCurve41 (φ • C).tangentAtB ⟨q, hq0, hq1⟩) = ⟦C⟧
        rw [hcan]
        exact Quotient.sound' ⟨φ, rfl⟩ }

/-! ### Global Automorphisms of `O ⊕ O(2)` and Proposition 3.6 (`\label{openmod}`) -/

section OpenModuliPV

/-- Global holomorphic bundle automorphisms of `E = O ⊕ O(2)` over `ℙ¹_ℂ` in the chart `U₀`:
lower-triangular matrices `[[a, 0], [c(X), d]]` with `a, d ∈ ℂˣ` and `deg c ≤ 2`
(corresponding to `H⁰(ℙ¹, End(O ⊕ O(2))) = ℂ ⊕ H⁰(O(2)) ⊕ ℂ`). -/
def IsAutO0O2 (G : GL (Fin 2) (RatFunc ℂ)) : Prop :=
  ∃ (a d : ℂˣ) (c : ℂ[X]), c.natDegree ≤ 2 ∧
    (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
      !![RatFunc.C (a : ℂ), 0; algebraMap ℂ[X] (RatFunc ℂ) c, RatFunc.C (d : ℂ)]

theorem isAutO0O2_def (G : GL (Fin 2) (RatFunc ℂ)) :
    IsAutO0O2 G ↔
      ∃ (a d : ℂˣ) (c : ℂ[X]), c.natDegree ≤ 2 ∧
        (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          !![RatFunc.C (a : ℂ), 0; algebraMap ℂ[X] (RatFunc ℂ) c, RatFunc.C (d : ℂ)] := by rfl

/-- Subgroup `Aut(O ⊕ O(2)) ≤ GL₂(ℂ(X))` of global holomorphic automorphisms of `O ⊕ O(2)`. -/
def autO0O2Subgroup : Subgroup (GL (Fin 2) (RatFunc ℂ)) where
  carrier := {G | IsAutO0O2 G}
  one_mem' := ⟨1, 1, 0, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro G₁ G₂ ⟨a₁, d₁, c₁, hc₁, hG₁⟩ ⟨a₂, d₂, c₂, hc₂, hG₂⟩
    refine ⟨a₁ * a₂, d₁ * d₂, c₁ * Polynomial.C (a₂ : ℂ) + Polynomial.C (d₁ : ℂ) * c₂, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_mul_le) (by simpa using hc₁)
      · exact le_trans (Polynomial.natDegree_mul_le) (by simpa using hc₂)
    · change (G₁ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * G₂ = _
      rw [hG₁, hG₂]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, RatFunc.algebraMap_C]
  inv_mem' := by
    rintro G ⟨a, d, c, hc, hG⟩
    refine ⟨a⁻¹, d⁻¹, Polynomial.C (-((a⁻¹ * d⁻¹ : ℂˣ) : ℂ)) * c, ?_, ?_⟩
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hc
    · have hmul :
          (!![RatFunc.C ((a⁻¹ : ℂˣ) : ℂ), 0;
              algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (-((a⁻¹ * d⁻¹ : ℂˣ) : ℂ)) * c),
              RatFunc.C ((d⁻¹ : ℂˣ) : ℂ)] : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 := by
        rw [hG]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
            Fin.reduceEq, not_false_eq_true, map_mul, map_neg, RatFunc.algebraMap_C,
            Units.val_mul, Units.val_inv_eq_inv_val]
        · rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ a.ne_zero, map_one]
        · ring
        · have ha : (RatFunc.C (a : ℂ) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero a.ne_zero
          have hd : (RatFunc.C (d : ℂ) : RatFunc ℂ) ≠ 0 := ratFunc_C_ne_zero d.ne_zero
          simp only [map_inv₀]
          field_simp
          ring
        · rw [mul_zero, zero_add, ← map_mul, inv_mul_cancel₀ d.ne_zero, map_one]
      have hGinv : ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
          !![RatFunc.C ((a⁻¹ : ℂˣ) : ℂ), 0;
            algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (-((a⁻¹ * d⁻¹ : ℂˣ) : ℂ)) * c),
            RatFunc.C ((d⁻¹ : ℂˣ) : ℂ)] := by
        have hright := congrArg (· * ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
          Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) hmul
        have hgg : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
            ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 :=
          congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
            (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (mul_inv_cancel G)
        rw [Matrix.mul_assoc, hgg, Matrix.mul_one, Matrix.one_mul] at hright
        exact hright.symm
      exact hGinv

/-- Holomorphic gauge equivalence of connection matrices on `E = O ⊕ O(2)` over `ℙ¹_ℂ`. -/
def HolomorphicGaugeEquivO0O2 (Ω₁ Ω₂ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) : Prop :=
  ∃ G ∈ autO0O2Subgroup, gaugeTransform G Ω₁ = Ω₂

theorem holomorphicGaugeEquivO0O2_refl (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    HolomorphicGaugeEquivO0O2 Ω Ω :=
  ⟨1, autO0O2Subgroup.one_mem, gaugeTransform_one Ω⟩

theorem holomorphicGaugeEquivO0O2_symm {Ω₁ Ω₂ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h : HolomorphicGaugeEquivO0O2 Ω₁ Ω₂) : HolomorphicGaugeEquivO0O2 Ω₂ Ω₁ := by
  rcases h with ⟨G, hG, rfl⟩
  exact ⟨G⁻¹, autO0O2Subgroup.inv_mem hG, by
    rw [← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩

theorem holomorphicGaugeEquivO0O2_trans {Ω₁ Ω₂ Ω₃ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h₁₂ : HolomorphicGaugeEquivO0O2 Ω₁ Ω₂) (h₂₃ : HolomorphicGaugeEquivO0O2 Ω₂ Ω₃) :
    HolomorphicGaugeEquivO0O2 Ω₁ Ω₃ := by
  rcases h₁₂ with ⟨G₁, hG₁, rfl⟩
  rcases h₂₃ with ⟨G₂, hG₂, rfl⟩
  exact ⟨G₁ * G₂, autO0O2Subgroup.mul_mem hG₁ hG₂, gaugeTransform_mul G₁ G₂ Ω₁⟩

/-- Setoid of holomorphic gauge equivalence on `E = O ⊕ O(2)` connection matrices. -/
@[expose] def holomorphicGaugeSetoidO0O2 : Setoid (Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) where
  r := HolomorphicGaugeEquivO0O2
  iseqv := ⟨holomorphicGaugeEquivO0O2_refl, holomorphicGaugeEquivO0O2_symm,
    holomorphicGaugeEquivO0O2_trans⟩

/-- Rigidity of the Diarra–Loray normal form under `Aut(O ⊕ O(2))`: any bundle automorphism
preserving the `pvOmegaZero` family is a nonzero scalar multiple of the identity, and the
parameters `(t, q, pHat)` are uniquely determined. -/
theorem pvOmegaZero_holomorphicGaugeEquiv_iff (κ : SpectralData)
    (p₁ p₂ : GenericPVParams) :
    HolomorphicGaugeEquivO0O2 (pvOmegaZero κ p₁.t p₁.q p₁.pHat)
      (pvOmegaZero κ p₂.t p₂.q p₂.pHat) ↔ p₁ = p₂ := by
  constructor
  · rintro ⟨G, hG, hgt⟩
    obtain ⟨a, d, c, hc, hGmat⟩ := hG
    have hGinv_mem : G⁻¹ ∈ autO0O2Subgroup := autO0O2Subgroup.inv_mem ⟨a, d, c, hc, hGmat⟩
    obtain ⟨a', d', c', -, hGinv_mat⟩ := hGinv_mem
    have hgg : ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * G = 1 :=
      congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
        (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (inv_mul_cancel G)
    have haa' : (a' : ℂ) * (a : ℂ) = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 0) hgg
      rw [hGinv_mat, hGmat] at h00
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        zero_mul, add_zero, ← map_mul] at h00
      exact RatFunc.C_injective (h00.trans (map_one RatFunc.C).symm)
    have hΩ01_ne : pvOmegaZero κ p₁.t p₁.q p₁.pHat 0 1 ≠ 0 := by
      rw [pvOmegaZero_zero_one_eq]
      exact div_ne_zero one_ne_zero (mul_ne_zero RatFunc.X_ne_zero
        (pow_ne_zero 2 ratFunc_X_sub_one_ne_zero))
    have h01_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 1) hgt
    rw [gaugeTransform_def, hGinv_mat, hGmat] at h01_eq
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pvOmegaZero_zero_zero, ratFuncMatrixDeriv_apply, ratFuncDeriv_C, ratFuncDeriv_zero,
      mul_zero, zero_mul, add_zero, zero_add] at h01_eq
    have hΩ01_same : pvOmegaZero κ p₂.t p₂.q p₂.pHat 0 1 =
        pvOmegaZero κ p₁.t p₁.q p₁.pHat 0 1 := by
      rw [pvOmegaZero_zero_one, pvOmegaZero_zero_one]
    rw [hΩ01_same] at h01_eq
    have ha'd : RatFunc.C ((a' : ℂ) * (d : ℂ)) = 1 := by
      have hmul : (RatFunc.C (a' : ℂ) * RatFunc.C (d : ℂ)) * pvOmegaZero κ p₁.t p₁.q p₁.pHat 0 1 =
          1 * pvOmegaZero κ p₁.t p₁.q p₁.pHat 0 1 := by
        rw [one_mul]
        linear_combination h01_eq
      rw [map_mul]
      exact mul_right_cancel₀ hΩ01_ne hmul
    have hd_eq_a : d = a := by
      apply Units.ext
      have h1 : (a' : ℂ) * (d : ℂ) = 1 := RatFunc.C_injective (ha'd.trans (map_one RatFunc.C).symm)
      have h2 : (a' : ℂ) * (d : ℂ) = (a' : ℂ) * (a : ℂ) := h1.trans haa'.symm
      exact mul_left_cancel₀ a'.ne_zero h2
    have h00_eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) ↦ M 0 0) hgt
    rw [gaugeTransform_def, hGinv_mat, hGmat] at h00_eq
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pvOmegaZero_zero_zero, ratFuncMatrixDeriv_apply, ratFuncDeriv_C,
      mul_zero, zero_mul, add_zero, zero_add] at h00_eq
    have hc_zero : algebraMap ℂ[X] (RatFunc ℂ) c = 0 := by
      have hprod : (RatFunc.C (a' : ℂ) * pvOmegaZero κ p₁.t p₁.q p₁.pHat 0 1) *
          algebraMap ℂ[X] (RatFunc ℂ) c = 0 := by
        linear_combination h00_eq
      exact (mul_eq_zero.mp hprod).resolve_left
        (mul_ne_zero (ratFunc_C_ne_zero a'.ne_zero) hΩ01_ne)
    have hG_scalar : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
        RatFunc.C (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) := by
      rw [hGmat, hd_eq_a, hc_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hGinv_scalar : ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) =
        RatFunc.C ((a⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) := by
      have h1 : (RatFunc.C ((a⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) *
          (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 := by
        rw [hG_scalar, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul, ← map_mul]
        simp
      have hright := congrArg (· * ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) h1
      have hgg' : (G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          ((G⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) = 1 :=
        congrArg (fun x : GL (Fin 2) (RatFunc ℂ) ↦
          (x : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) (mul_inv_cancel G)
      rw [Matrix.mul_assoc, hgg', Matrix.mul_one, Matrix.one_mul] at hright
      exact hright.symm
    have hΩ_eq : pvOmegaZero κ p₁.t p₁.q p₁.pHat = pvOmegaZero κ p₂.t p₂.q p₂.pHat := by
      rw [← hgt, gaugeTransform_def, hGinv_scalar, hG_scalar]
      have hdG : ratFuncMatrixDeriv (RatFunc.C (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))) =
          0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hdG, Matrix.mul_zero, add_zero, smul_mul_assoc, Matrix.one_mul, mul_smul_comm,
        Matrix.mul_one, smul_smul, ← map_mul]
      simp
    have ht_eq : p₁.t = p₂.t := by
      have hdp := congrArg (fun Ω ↦ connDoublePoleAt Ω 1 1 1) hΩ_eq
      rw [pvOmegaZero_doublePole_one, pvOmegaZero_doublePole_one] at hdp
      exact Units.ext (by simpa using hdp)
    have hq_eq : p₁.q = p₂.q := by
      apply Subtype.ext
      by_contra hqne
      have hres1 := congrArg (fun Ω ↦ connResAt Ω (p₁.q.1 : OnePoint ℂ) 1 1) hΩ_eq
      rw [pvOmegaZero_res_q] at hres1
      have hres2 : connResAt (pvOmegaZero κ p₂.t p₂.q p₂.pHat) (p₁.q.1 : OnePoint ℂ) 1 1 = 0 := by
        have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
        have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
        have hxq2 : (RatFunc.X : RatFunc ℂ) - RatFunc.C p₂.q.1 ≠ 0 :=
          ratFunc_X_sub_C_ne_zero p₂.q.1
        have hr : (RatFunc.X - RatFunc.C p₁.q.1) * pvOmegaZero κ p₂.t p₂.q p₂.pHat 1 1 =
            algebraMap ℂ[X] (RatFunc ℂ)
                ((((Polynomial.C (p₂.t : ℂ) - Polynomial.C κ.κ₁ * (Polynomial.X - 1)) *
                    Polynomial.X - Polynomial.C κ.κ₀ * (Polynomial.X - 1) ^ 2) *
                  (Polynomial.X - Polynomial.C p₂.q.1) -
                  Polynomial.X * (Polynomial.X - 1) ^ 2) *
                  (Polynomial.X - Polynomial.C p₁.q.1)) /
              algebraMap ℂ[X] (RatFunc ℂ)
                (Polynomial.X * (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C p₂.q.1)) := by
          simp only [pvOmegaZero_one_one, map_sub, map_mul, map_pow, map_one,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X]
          field_simp
        have hq_ne : (Polynomial.X * (Polynomial.X - 1) ^ 2 *
            (Polynomial.X - Polynomial.C p₂.q.1) : ℂ[X]).eval p₁.q.1 ≠ 0 := by
          simp [p₁.q.2.1, sub_ne_zero.mpr p₁.q.2.2, sub_ne_zero.mpr hqne]
        have hev := ratFunc_eval_eq_div_of_ne_zero hr hq_ne
        rw [connResAt_apply, ratFuncOneForm_residue_coe_eq_eval hev.1, hev.2]
        simp
      rw [hres2] at hres1
      simp at hres1
    have hp_eq : p₁.pHat = p₂.pHat := by
      have hres := congrArg (fun Ω ↦ connResAt Ω (p₁.q.1 : OnePoint ℂ) 1 0) hΩ_eq
      rw [pvOmegaZero_res_q, hq_eq, pvOmegaZero_res_q] at hres
      simpa using hres
    ext
    · exact congrArg Units.val ht_eq
    · exact congrArg Subtype.val hq_eq
    · exact hp_eq
  · rintro rfl
    exact holomorphicGaugeEquivO0O2_refl _

/-- Predicate characterizing connection matrices on `E = O ⊕ O(2)` that are holomorphically
gauge equivalent to a generic PV connection in Diarra–Loray normal form with spectral data `κ`. -/
def IsGenericPVConnection (κ : SpectralData) (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) : Prop :=
  ∃ p : GenericPVParams, HolomorphicGaugeEquivO0O2 (pvOmegaZero κ p.t p.q p.pHat) Ω

theorem isGenericPVConnection_respects (κ : SpectralData)
    {Ω₁ Ω₂ : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)} (h12 : HolomorphicGaugeEquivO0O2 Ω₁ Ω₂) :
    IsGenericPVConnection κ Ω₁ = IsGenericPVConnection κ Ω₂ :=
  propext ⟨fun ⟨p, hp⟩ ↦ ⟨p, holomorphicGaugeEquivO0O2_trans hp h12⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, holomorphicGaugeEquivO0O2_trans hp (holomorphicGaugeEquivO0O2_symm h12)⟩⟩

/-- Open moduli locus of generic PV connections with fixed residual spectral data `κ`,
as holomorphic gauge equivalence classes on `E = O ⊕ O(2)`. -/
@[ext]
structure GenericPVConnectionModuli (κ : SpectralData) where
  /-- Holomorphic gauge equivalence class on `E = O ⊕ O(2)`. -/
  gaugeClass : Quotient holomorphicGaugeSetoidO0O2
  /-- Witness that the class contains a generic PV connection in Diarra–Loray normal form. -/
  isGeneric : Quotient.liftOn gaugeClass (IsGenericPVConnection κ)
    (fun _ _ h ↦ isGenericPVConnection_respects κ h)

/-- Every class in `GenericPVConnectionModuli κ` admits a Diarra–Loray normal-form
representative `pvOmegaZero κ p.t p.q p.pHat`. -/
theorem exists_params_of_genericPVConnectionModuli (κ : SpectralData)
    (c : GenericPVConnectionModuli κ) :
    ∃ p : GenericPVParams,
      Quotient.mk holomorphicGaugeSetoidO0O2 (pvOmegaZero κ p.t p.q p.pHat) = c.gaugeClass := by
  rcases c with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ Ω =>
    rcases hq with ⟨p, hp⟩
    exact ⟨p, Quotient.sound (s := holomorphicGaugeSetoidO0O2) hp⟩

/-- **Proposition 3.6 (`\label{openmod}`).** The open locus `GenericPVConnectionModuli κ` of
generic PV connections with fixed spectral data `κ` is canonically bijective to the trivial
rank-one bundle `ModuliCurveM × ℂ`. -/
noncomputable def openmodEquiv (κ : SpectralData) :
    GenericPVConnectionModuli κ ≃ ModuliCurveM × ℂ :=
  Equiv.symm
    { toFun := fun x ↦
        ⟨Quotient.mk holomorphicGaugeSetoidO0O2 (pvOmegaZero κ x.1.1 x.1.2 x.2),
          ⟨⟨x.1.1, x.1.2, x.2⟩, holomorphicGaugeEquivO0O2_refl _⟩⟩
      invFun := fun c ↦
        let p := Classical.choose (exists_params_of_genericPVConnectionModuli κ c)
        ((p.t, p.q), p.pHat)
      left_inv := fun ⟨⟨t, q⟩, pHat⟩ ↦ by
        dsimp only
        have hspec := Classical.choose_spec (exists_params_of_genericPVConnectionModuli κ
          ⟨Quotient.mk holomorphicGaugeSetoidO0O2 (pvOmegaZero κ t q pHat),
            ⟨⟨t, q, pHat⟩, holomorphicGaugeEquivO0O2_refl _⟩⟩)
        have hrel : HolomorphicGaugeEquivO0O2
            (pvOmegaZero κ
              (Classical.choose (exists_params_of_genericPVConnectionModuli κ
                ⟨Quotient.mk holomorphicGaugeSetoidO0O2 (pvOmegaZero κ t q pHat),
                  ⟨⟨t, q, pHat⟩, holomorphicGaugeEquivO0O2_refl _⟩⟩)).t
              (Classical.choose (exists_params_of_genericPVConnectionModuli κ
                ⟨Quotient.mk holomorphicGaugeSetoidO0O2 (pvOmegaZero κ t q pHat),
                  ⟨⟨t, q, pHat⟩, holomorphicGaugeEquivO0O2_refl _⟩⟩)).q
              (Classical.choose (exists_params_of_genericPVConnectionModuli κ
                ⟨Quotient.mk holomorphicGaugeSetoidO0O2 (pvOmegaZero κ t q pHat),
                  ⟨⟨t, q, pHat⟩, holomorphicGaugeEquivO0O2_refl _⟩⟩)).pHat)
            (pvOmegaZero κ t q pHat) :=
          Quotient.exact (s := holomorphicGaugeSetoidO0O2) hspec
        have heq := (pvOmegaZero_holomorphicGaugeEquiv_iff κ _ ⟨t, q, pHat⟩).mp hrel
        exact congrArg (fun p : GenericPVParams ↦ ((p.t, p.q), p.pHat)) heq
      right_inv := fun c ↦ by
        apply GenericPVConnectionModuli.ext
        exact Classical.choose_spec (exists_params_of_genericPVConnectionModuli κ c) }

/-- **Proposition 3.6 (`\label{openmod}`, irregular-curve form).** Canonical identification of
generic PV connection classes with pairs consisting of a `PGL₂(ℂ)`-equivalence class of
signature-`(1, 2, 1, 1)` rational irregular curves and an accessory parameter `pHat ∈ ℂ`. -/
noncomputable def openmodEquivCurve (κ : SpectralData) :
    GenericPVConnectionModuli κ ≃
      Quotient (MulAction.orbitRel PGL(2, ℂ) RationalIrregularCurve41) × ℂ :=
  (openmodEquiv κ).trans (Equiv.prodCongr rationalIrregularCurve41_moduli_equiv.symm (Equiv.refl ℂ))

end OpenModuliPV

end Papers.arxiv_2511_04561

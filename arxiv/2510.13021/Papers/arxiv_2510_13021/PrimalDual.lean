module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13021.PrimalEnergy
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

/-!
# Convex Conjugate Dual, Interface Normal Stress, and LP Duality

Formalizes in Lean with standard axioms Sections 2.5 (convex conjugate and weak duality) and 4.1
(linear program reformulation and strong LP/Farkas duality) of `arXiv:2510.13021` (*"Computation
of stresses in jammed packings modeled with Tresca friction"*):
1. Edge force duality pairing, convex conjugate functional $\mathtt{E}^*(\mathbf{f})$,
   Fenchel–Young weak duality, conic `{0, ⊤}` characterization, and counterexample to literal
   Proposition 4 on `twoCellSquareMesh` under nonzero net boundary load.
2. Reconstructed internal interface normal stress `interfaceNormalStress`, action-reaction symmetry
   $\boldsymbol{\lambda}_{e, c_+} = -\boldsymbol{\lambda}_{e, c_-}$, and equilibrium sum identity.
3. Section 4.1 linear program equivalence (`isPrimalMinimizer_iff_isLPPrimalOptimal`), repaired
   weak duality (`weak_duality_primalEnergy`, `weak_duality_lpPrimalObj`), complementary slackness
   (`primalEnergy_eq_zero_iff_complementarity`), Farkas strong duality
   (`bddBelow_primalEnergy_iff_exists_isLagrangianDualFeasible`), and dual non-uniqueness on
   `fourCellSquareMesh`.

## Main declarations

* Section 2.5: `PolygonalPackingMesh.EdgeForce`, `edgeForcePairing`, `convexConjugateEnergy`,
  `fenchel_young_extendedPrimalEnergy`, `convexConjugateEnergy_eq_zero_or_top`,
  `counterexample_literal_weak_duality_twoCell`, `interfaceNormalStress`,
  `interfaceNormalStress_plusCell_eq_neg_minusCell`.
* Section 4.1: `IsLPPrimalFeasible`, `lpPrimalObj`, `IsLPPrimalOptimal`, `absTangentLift`,
  `isPrimalMinimizer_iff_isLPPrimalOptimal`, `bdryCellForce`, `IsLagrangianDualFeasible`,
  `weak_duality_primalEnergy`, `primalEnergy_eq_zero_iff_complementarity`,
  `bddBelow_primalEnergy_iff_exists_isLagrangianDualFeasible`,
  `exists_distinct_dual_fourCell_homogeneousCompression`.

## Formalization Notes

* Proposition 4: omits $\sum \mathbf{u}_i = 0$; `twoCellSquareMesh` under
  tensile boundary load gives negative primal energy below $\mathtt{E}^*(\mathbf{f}) = 0$.
  Adding multiplier $\mu$ (`IsLagrangianDualFeasible`) restores duality.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Module Set TopologicalSpace Filter
open scoped EuclideanGeometry InnerProductSpace Matrix

namespace Papers.arxiv_2510_13021

noncomputable section

namespace PolygonalPackingMesh

variable {Cell Edge : Type*} [Fintype Cell] [Fintype Edge]
variable (M : PolygonalPackingMesh Cell Edge)

/-! ### Section 2.5: Convex Conjugate, Weak Duality Counterexample & Interface Normal Stress -/

/-- Space $W^2$ of internal edge force pairs $(f_e^n, f_e^t)_{e \in \mathcal{E}^i}$. -/
abbrev EdgeForce : Type _ := M.interiorEdges → ℝ × ℝ

/-- Duality pairing $\langle \mathbf{f}, \mathbf{u}\rangle = \sum_{e \in \mathcal{E}^i}
(f_e^n \langle [\mathbf{u}]_e, \mathbf{n}_e\rangle +
f_e^t \langle [\mathbf{u}]_e, \mathbf{t}_e\rangle)$. -/
def edgeForcePairing (f : M.EdgeForce) (u : M.CellDisp) : ℝ :=
  ∑ e ∈ M.interiorEdges.attach,
    ((f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ +
      (f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ)

/-- Definitional unfolding of `edgeForcePairing`. -/
theorem edgeForcePairing_def (f : M.EdgeForce) (u : M.CellDisp) : M.edgeForcePairing f u =
    ∑ e ∈ M.interiorEdges.attach, ((f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ +
      (f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ) := rfl

@[simp] theorem edgeForcePairing_zero_right (f : M.EdgeForce) : M.edgeForcePairing f 0 = 0 := by
  simp [edgeForcePairing_def, edgeJump_apply]

@[simp] theorem edgeForcePairing_zero_left (u : M.CellDisp) : M.edgeForcePairing 0 u = 0 := by
  simp [edgeForcePairing_def]

theorem edgeForcePairing_smul_right (f : M.EdgeForce) (t : ℝ) (u : M.CellDisp) :
    M.edgeForcePairing f (t • u) = t * M.edgeForcePairing f u := by
  have hj : ∀ e, M.edgeJump e (t • u) = t • M.edgeJump e u := fun e ↦ by
    simp [edgeJump_apply, smul_sub]
  simp only [edgeForcePairing_def, hj, real_inner_smul_left]
  simp_rw [mul_left_comm _ t, ← mul_add, ← Finset.mul_sum]

/-- Convex conjugate dual functional $\mathtt{E}^*(\mathbf{f})$. -/
def convexConjugateEnergy [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce) : EReal :=
  ⨆ u : M.CellDisp, ((M.edgeForcePairing f u : EReal) - M.extendedPrimalEnergy s_T g u)

/-- Definitional unfolding of `convexConjugateEnergy`. -/
theorem convexConjugateEnergy_def [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce) :
    M.convexConjugateEnergy s_T g f =
      ⨆ u : M.CellDisp, ((M.edgeForcePairing f u : EReal) - M.extendedPrimalEnergy s_T g u) := rfl

private lemma convexConjugateEnergy_nonneg [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce) :
    (0 : EReal) ≤ M.convexConjugateEnergy s_T g f := by
  have h := le_iSup (fun v : M.CellDisp ↦
    ((M.edgeForcePairing f v : EReal) - M.extendedPrimalEnergy s_T g v)) 0
  rwa [edgeForcePairing_zero_right, M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g
    M.isNonInterpenetrating_zero, M.primalEnergy_zero, EReal.coe_zero, sub_zero] at h

private lemma convexConjugateEnergy_ne_bot [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce) :
    M.convexConjugateEnergy s_T g f ≠ ⊥ :=
  ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (M.convexConjugateEnergy_nonneg s_T g f))

private lemma extendedPrimalEnergy_ne_bot [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.extendedPrimalEnergy s_T g u ≠ ⊥ := by
  by_cases h : M.IsNonInterpenetrating u
  · rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g h]; exact EReal.coe_ne_bot _
  · rw [M.extendedPrimalEnergy_of_not_isNonInterpenetrating s_T g h]; simp

/-- Fenchel–Young inequality: $\langle \mathbf{f}, \mathbf{u}\rangle \le \mathtt{E}(\mathbf{u}) +
\mathtt{E}^*(\mathbf{f})$. -/
theorem fenchel_young_extendedPrimalEnergy [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    (u : M.CellDisp) :
    (M.edgeForcePairing f u : EReal) ≤
      M.extendedPrimalEnergy s_T g u + M.convexConjugateEnergy s_T g f := by
  by_cases hnon : M.IsNonInterpenetrating u
  · have hle : ((M.edgeForcePairing f u : EReal) - M.extendedPrimalEnergy s_T g u) ≤
        M.convexConjugateEnergy s_T g f :=
      le_iSup (fun v : M.CellDisp ↦
        ((M.edgeForcePairing f v : EReal) - M.extendedPrimalEnergy s_T g v)) u
    rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hnon] at hle ⊢
    rcases eq_or_ne (M.convexConjugateEnergy s_T g f) ⊤ with htop | hntop
    · rw [htop, EReal.coe_add_top]; exact le_top
    · have hbot := M.convexConjugateEnergy_ne_bot s_T g f
      rw [← EReal.coe_toReal hntop hbot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hntop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · rw [M.extendedPrimalEnergy_of_not_isNonInterpenetrating s_T g hnon,
      EReal.top_add_of_ne_bot (M.convexConjugateEnergy_ne_bot s_T g f)]; exact le_top

/-- Fenchel weak duality at zero dual variable: $-\mathtt{E}^*(0) \le \mathtt{E}(\mathbf{u})$. -/
theorem neg_convexConjugateEnergy_zero_le [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    -M.convexConjugateEnergy s_T g 0 ≤ M.extendedPrimalEnergy s_T g u := by
  have h := M.fenchel_young_extendedPrimalEnergy s_T g 0 u
  rw [edgeForcePairing_zero_left, EReal.coe_zero] at h
  by_cases htop : M.convexConjugateEnergy s_T g 0 = ⊤
  · rw [htop]; simp
  · by_cases hutop : M.extendedPrimalEnergy s_T g u = ⊤
    · rw [hutop]; exact le_top
    · have hbot := M.convexConjugateEnergy_ne_bot s_T g 0
      have hubot := M.extendedPrimalEnergy_ne_bot s_T g u
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hutop hubot, ← EReal.coe_add,
        EReal.coe_nonneg] at h
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hutop hubot, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]; linarith

/-- Equivalence characterizing when $\mathtt{E}^*(\mathbf{f}) = 0$. -/
theorem convexConjugateEnergy_eq_zero_iff [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce) :
    M.convexConjugateEnergy s_T g f = 0 ↔
      ∀ u : M.CellDisp, M.IsNonInterpenetrating u →
        M.edgeForcePairing f u ≤ M.primalEnergy s_T g u := by
  refine ⟨fun h0 u hu ↦ ?_, fun hle ↦ le_antisymm ?_ (M.convexConjugateEnergy_nonneg s_T g f)⟩
  · have h := M.fenchel_young_extendedPrimalEnergy s_T g f u
    rwa [h0, add_zero, M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hu,
      EReal.coe_le_coe_iff] at h
  · refine iSup_le fun u ↦ ?_
    by_cases hu : M.IsNonInterpenetrating u
    · rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g hu, ← EReal.coe_sub,
        EReal.coe_nonpos]; exact sub_nonpos.mpr (hle u hu)
    · rw [M.extendedPrimalEnergy_of_not_isNonInterpenetrating s_T g hu, EReal.sub_top]; exact bot_le

/-- Conic $\{0, +\infty\}$ dichotomy for the convex conjugate $\mathtt{E}^*(\mathbf{f})$. -/
theorem convexConjugateEnergy_eq_zero_or_top [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    [Decidable (∀ u : M.CellDisp, M.IsNonInterpenetrating u →
      M.edgeForcePairing f u ≤ M.primalEnergy s_T g u)] :
    M.convexConjugateEnergy s_T g f =
      if (∀ u : M.CellDisp, M.IsNonInterpenetrating u →
        M.edgeForcePairing f u ≤ M.primalEnergy s_T g u) then 0 else ⊤ := by
  split_ifs with hle
  · exact (M.convexConjugateEnergy_eq_zero_iff s_T g f).mpr hle
  · push Not at hle; obtain ⟨u, hu, hgt⟩ := hle
    have hd_pos : 0 < M.edgeForcePairing f u - M.primalEnergy s_T g u := sub_pos.mpr hgt
    by_contra hntop
    have hbot := M.convexConjugateEnergy_ne_bot s_T g f
    let r : ℝ := (M.convexConjugateEnergy s_T g f).toReal
    let t : ℝ := (|r| + 1) / (M.edgeForcePairing f u - M.primalEnergy s_T g u)
    have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hd_pos.le
    have hsup := le_iSup (fun v : M.CellDisp ↦
      ((M.edgeForcePairing f v : EReal) - M.extendedPrimalEnergy s_T g v)) (t • u)
    change _ ≤ M.convexConjugateEnergy s_T g f at hsup
    rw [M.extendedPrimalEnergy_of_isNonInterpenetrating s_T g
        (M.isNonInterpenetrating_smul hu ht_nonneg),
      M.edgeForcePairing_smul_right, M.primalEnergy_smul_of_nonneg s_T g ht_nonneg,
      ← EReal.coe_sub, ← mul_sub, div_mul_cancel₀ _ hd_pos.ne',
      ← EReal.coe_toReal hntop hbot, EReal.coe_le_coe_iff] at hsup
    linarith [le_abs_self r]

/-- Unconstrained weak-duality failure under nonzero net boundary load: on `twoCellSquareMesh`
with $s_T = 1$ and tensile load $\mathbf{g} = \mathbf{n}$, $\mathbf{f} = (-1, 0)$ has
$\mathtt{E}^*(\mathbf{f}) = 0$, while feasible $\mathbf{u} = ((-1, 0), (1, 0))$ attains
$\mathtt{E}(\mathbf{u}) = -2 < 0$. -/
theorem counterexample_literal_weak_duality_twoCell :
    let f : twoCellSquareMesh.EdgeForce := fun _ ↦ (-1, 0)
    let u : twoCellSquareMesh.CellDisp := WithLp.toLp 2 ![!₂[-1, 0], !₂[1, 0]]
    twoCellSquareMesh.convexConjugateEnergy 1 unitSquareOutwardNormal f = 0 ∧
      twoCellSquareMesh.IsPrimalFeasible u ∧
      twoCellSquareMesh.extendedPrimalEnergy 1 unitSquareOutwardNormal u = (-2 : EReal) ∧
      twoCellSquareMesh.extendedPrimalEnergy 1 unitSquareOutwardNormal u <
        twoCellSquareMesh.convexConjugateEnergy 1 unitSquareOutwardNormal f := by
  intro f u
  have hprimal_eq : ∀ v : twoCellSquareMesh.CellDisp,
      twoCellSquareMesh.primalEnergy 1 unitSquareOutwardNormal v =
        |⟪twoCellSquareMesh.edgeJump 0 v, twoCellSquareMesh.edgeTangent 0⟫_ℝ| -
          ⟪twoCellSquareMesh.edgeJump 0 v, twoCellSquareMesh.edgeNormal 0⟫_ℝ := by
    intro v
    have hdiv := twoCellSquareMesh.externalWork_eq_neg_sum_interior
      edgeAvgLoad_neg_unitSquareOutwardNormal_twoCell v
    have hext_neg : twoCellSquareMesh.externalWork (-unitSquareOutwardNormal) v =
        -twoCellSquareMesh.externalWork unitSquareOutwardNormal v := by
      simp only [externalWork_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show twoCellSquareMesh.edgeAvgLoad (-unitSquareOutwardNormal) e =
        -twoCellSquareMesh.edgeAvgLoad unitSquareOutwardNormal e by
          simp [edgeAvgLoad_def, integral_neg], inner_neg_left]; ring
    have hlen0 : twoCellSquareMesh.edgeLen 0 = 1 := by
      have hs : twoCellSquareMesh.edgeStart 0 = !₂[2⁻¹, 0] := rfl
      have he : twoCellSquareMesh.edgeEnd 0 = !₂[2⁻¹, 1] := rfl
      rw [edgeLen_def, EuclideanSpace.dist_eq, Fin.sum_univ_two, hs, he]
      simp [Real.dist_eq]
    rw [hext_neg] at hdiv
    rw [primalEnergy_def, show twoCellSquareMesh.externalWork unitSquareOutwardNormal v =
        ∑ e ∈ twoCellSquareMesh.interiorEdges, twoCellSquareMesh.edgeLen e *
          ⟪twoCellSquareMesh.edgeJump e v, twoCellSquareMesh.edgeNormal e⟫_ℝ from by linarith,
      show twoCellSquareMesh.interiorEdges = {0} from rfl, Finset.sum_singleton,
      Finset.sum_singleton, pairEnergy_def, hlen0]; ring
  have hconj : twoCellSquareMesh.convexConjugateEnergy 1 unitSquareOutwardNormal f = 0 := by
    rw [twoCellSquareMesh.convexConjugateEnergy_eq_zero_iff]; intro v _
    have hattach : (Finset.univ : Finset twoCellSquareMesh.interiorEdges) = {⟨0, by decide⟩} := by
      ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]
      fin_cases e <;> first | rfl | exact False.elim ((by revert he; decide) : False)
    have hpair : twoCellSquareMesh.edgeForcePairing f v =
        -⟪twoCellSquareMesh.edgeJump 0 v, twoCellSquareMesh.edgeNormal 0⟫_ℝ := by
      rw [edgeForcePairing_def, ← Finset.univ_eq_attach, hattach, Finset.sum_singleton]; simp [f]
    rw [hpair, hprimal_eq]
    linarith [abs_nonneg ⟪twoCellSquareMesh.edgeJump 0 v, twoCellSquareMesh.edgeTangent 0⟫_ℝ]
  have hfeas : twoCellSquareMesh.IsPrimalFeasible u := by
    refine ⟨fun e he ↦ ?_, by ext k; fin_cases k <;> simp [Fin.sum_univ_two, u]⟩
    obtain rfl : e = 0 := Finset.mem_singleton.mp he
    have hp : twoCellSquareMesh.plusCell 0 = 1 := rfl
    have hm : twoCellSquareMesh.minusCell 0 = 0 := rfl
    have hn : twoCellSquareMesh.edgeNormal 0 = !₂[1, 0] := rfl
    rw [edgeJump_apply, hp, hm, hn]
    simp [u, PiLp.inner_apply, Fin.sum_univ_two]
  have heval :
      twoCellSquareMesh.extendedPrimalEnergy 1 unitSquareOutwardNormal u = (-2 : EReal) := by
    rw [twoCellSquareMesh.extendedPrimalEnergy_of_isNonInterpenetrating 1 _ hfeas.1, hprimal_eq u]
    have hj : twoCellSquareMesh.edgeJump 0 u = !₂[2, 0] := by
      have hp : twoCellSquareMesh.plusCell 0 = 1 := rfl
      have hm : twoCellSquareMesh.minusCell 0 = 0 := rfl
      rw [edgeJump_apply, hp, hm]
      ext k; fin_cases k <;> simp [u]; norm_num
    have ht : twoCellSquareMesh.edgeTangent 0 = !₂[0, 1] := by
      have hn : twoCellSquareMesh.edgeNormal 0 = !₂[1, 0] := rfl
      rw [edgeTangent_def, hn]; simp [quarterTurn_eq]
    have hr : |⟪twoCellSquareMesh.edgeJump 0 u, twoCellSquareMesh.edgeTangent 0⟫_ℝ| -
        ⟪twoCellSquareMesh.edgeJump 0 u, twoCellSquareMesh.edgeNormal 0⟫_ℝ = (-2 : ℝ) := by
      rw [hj, ht, show twoCellSquareMesh.edgeNormal 0 = !₂[1, 0] from rfl]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]; norm_num
    rw [hr]; rfl
  refine ⟨hconj, hfeas, heval, ?_⟩
  rw [hconj, heval]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Reconstructed internal interface normal stress vector
$\boldsymbol{\lambda}_{e,c} := |e|^{-1} \langle \mathbf{n}_c, \mathbf{n}_e\rangle
(f_e^n \mathbf{n}_e + f_e^t \mathbf{t}_e)$. -/
def interfaceNormalStress [DecidableEq Edge] (f : M.EdgeForce) (c : Cell)
    (e : M.interiorEdges) : EuclideanSpace ℝ (Fin 2) :=
  (M.edgeLen e.1)⁻¹ • (⟪M.cellOutwardNormal c e.1, M.edgeNormal e.1⟫_ℝ •
    ((f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1))

/-- Definitional unfolding of `interfaceNormalStress`. -/
theorem interfaceNormalStress_def [DecidableEq Edge] (f : M.EdgeForce) (c : Cell)
    (e : M.interiorEdges) : M.interfaceNormalStress f c e =
    (M.edgeLen e.1)⁻¹ • (⟪M.cellOutwardNormal c e.1, M.edgeNormal e.1⟫_ℝ •
      ((f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1)) := rfl

/-- Action-reaction symmetry: $\boldsymbol{\lambda}_{e, c_+} = -\boldsymbol{\lambda}_{e, c_-}$.
-/
theorem interfaceNormalStress_plusCell_eq_neg_minusCell [DecidableEq Edge] (f : M.EdgeForce)
    (e : M.interiorEdges) : M.interfaceNormalStress f (M.plusCell e.1) e =
    -M.interfaceNormalStress f (M.minusCell e.1) e := by
  simp only [interfaceNormalStress_def, M.cellOutwardNormal_plusCell e.2,
    M.cellOutwardNormal_minusCell e.2, inner_neg_left, neg_smul, smul_neg]

/-- Symmetric action-reaction sum form $\boldsymbol{\lambda}_{e, c_+} +
\boldsymbol{\lambda}_{e, c_-} = 0$. -/
theorem interfaceNormalStress_plusCell_add_minusCell [DecidableEq Edge] (f : M.EdgeForce)
    (e : M.interiorEdges) : M.interfaceNormalStress f (M.plusCell e.1) e +
    M.interfaceNormalStress f (M.minusCell e.1) e = 0 := by
  rw [M.interfaceNormalStress_plusCell_eq_neg_minusCell, neg_add_cancel]

/-- Summing length-weighted interface normal stresses over all internal edges recovers
`internalEquilibriumMap M f c`. -/
theorem sum_edgeLen_smul_interfaceNormalStress [DecidableEq Edge] [DecidableEq Cell]
    (f : M.EdgeForce) (c : Cell) :
    ∑ e : M.interiorEdges, M.edgeLen e.1 • M.interfaceNormalStress f c e =
      internalEquilibriumMap M f c := by
  rw [internalEquilibriumMap_apply, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [interfaceNormalStress_def, smul_smul, mul_inv_cancel₀ (M.edgeLen_pos e.1).ne', one_smul]
  by_cases hm : c = M.minusCell e.1
  · subst hm; simp [M.cellOutwardNormal_minusCell e.2, M.norm_edgeNormal e.1]
  · by_cases hp : c = M.plusCell e.1
    · subst hp; simp [hm, M.cellOutwardNormal_plusCell e.2, M.norm_edgeNormal e.1]; abel
    · have hnot : ¬ ∃ i : Fin (M.numVertices c), M.cellEdge c i = e.1 := by
        rw [M.mem_cellEdge_interior_iff e.2 c]; exact not_or.mpr ⟨hm, hp⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), ite_eq_right_iff.mpr (fun h ↦ (hp h).elim),
        cellOutwardNormal_def, dite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), inner_zero_left,
        zero_smul]

/-! ### Section 4.1: Linear Program Equivalence, Repaired Duality & Farkas Strong Duality -/

/-- Linear-program primal feasibility. -/
def IsLPPrimalFeasible (u : M.CellDisp) (v : M.interiorEdges → ℝ) : Prop :=
  M.IsNonInterpenetrating u ∧
    (∀ e : M.interiorEdges, ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ ≤ v e ∧
      -⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ ≤ v e) ∧ M.HasZeroMeanDisp u

/-- Definitional unfolding of `IsLPPrimalFeasible`. -/
theorem isLPPrimalFeasible_def (u : M.CellDisp) (v : M.interiorEdges → ℝ) :
    M.IsLPPrimalFeasible u v = (M.IsNonInterpenetrating u ∧
      (∀ e : M.interiorEdges, ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ ≤ v e ∧
        -⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ ≤ v e) ∧ M.HasZeroMeanDisp u) := rfl

/-- Linear-program primal objective $\sum_{e \in \mathcal{E}^i} s_T |e| v_e -
E_{\mathrm{ext}}(\mathbf{u})$. -/
def lpPrimalObj [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : M.CellDisp) (v : M.interiorEdges → ℝ) : ℝ :=
  (∑ e ∈ M.interiorEdges.attach, s_T * M.edgeLen e.1 * v e) - M.externalWork g u

/-- Definitional unfolding of `lpPrimalObj`. -/
theorem lpPrimalObj_def [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : M.CellDisp) (v : M.interiorEdges → ℝ) : M.lpPrimalObj s_T g u v =
    (∑ e ∈ M.interiorEdges.attach, s_T * M.edgeLen e.1 * v e) - M.externalWork g u := rfl

/-- Optimality predicate for the primal linear program. -/
def IsLPPrimalOptimal [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : M.CellDisp) (v : M.interiorEdges → ℝ) : Prop :=
  M.IsLPPrimalFeasible u v ∧ ∀ u' v', M.IsLPPrimalFeasible u' v' →
    M.lpPrimalObj s_T g u v ≤ M.lpPrimalObj s_T g u' v'

/-- Definitional unfolding of `IsLPPrimalOptimal`. -/
theorem isLPPrimalOptimal_def [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : M.CellDisp) (v : M.interiorEdges → ℝ) : M.IsLPPrimalOptimal s_T g u v =
    (M.IsLPPrimalFeasible u v ∧ ∀ u' v', M.IsLPPrimalFeasible u' v' →
      M.lpPrimalObj s_T g u v ≤ M.lpPrimalObj s_T g u' v') := rfl

/-- Canonical tangential absolute-value lift $v(\mathbf{u})_e := |\langle [\mathbf{u}]_e,
\mathbf{t}_e\rangle|$. -/
def absTangentLift (u : M.CellDisp) : M.interiorEdges → ℝ :=
  fun e ↦ |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ|

private lemma isLPPrimalFeasible_iff_abs (u : M.CellDisp) (v : M.interiorEdges → ℝ) :
    M.IsLPPrimalFeasible u v ↔
      M.IsPrimalFeasible u ∧ ∀ e : M.interiorEdges, M.absTangentLift u e ≤ v e := by
  simp only [isLPPrimalFeasible_def, isPrimalFeasible_def, absTangentLift, abs_le]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, fun e ↦ ⟨by linarith [(h2 e).2], (h2 e).1⟩⟩,
    fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, fun e ↦ ⟨(h2 e).2, by linarith [(h2 e).1]⟩, h3⟩⟩

private lemma primalEnergy_le_lpPrimalObj [DecidableEq Edge] {s_T : ℝ} (hs : 0 ≤ s_T)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {u : M.CellDisp} {v : M.interiorEdges → ℝ} (hfeas : M.IsLPPrimalFeasible u v) :
    M.primalEnergy s_T g u ≤ M.lpPrimalObj s_T g u v := by
  have hv := ((M.isLPPrimalFeasible_iff_abs u v).mp hfeas).2
  rw [primalEnergy_def, lpPrimalObj_def,
    ← Finset.sum_attach M.interiorEdges (fun e ↦ M.pairEnergy s_T e u)]
  exact sub_le_sub_right (Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (hv e) (mul_nonneg hs (M.edgeLen_pos e.1).le)) _

private lemma lpPrimalObj_absTangentLift [DecidableEq Edge] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.lpPrimalObj s_T g u (M.absTangentLift u) = M.primalEnergy s_T g u := by
  rw [lpPrimalObj_def, primalEnergy_def,
    ← Finset.sum_attach M.interiorEdges (fun e ↦ M.pairEnergy s_T e u)]; rfl

/-- Exact equivalence between primal minimizers and LP primal optima for $0 \le s_T$. -/
theorem isPrimalMinimizer_iff_isLPPrimalOptimal [DecidableEq Edge] {s_T : ℝ} (hs : 0 ≤ s_T)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.IsPrimalMinimizer s_T g u ↔ M.IsLPPrimalOptimal s_T g u (M.absTangentLift u) := by
  refine ⟨fun ⟨hu, hmin⟩ ↦ ⟨(M.isLPPrimalFeasible_iff_abs u _).mpr ⟨hu, fun _ ↦ le_rfl⟩,
      fun u' v' hv' ↦ ?_⟩,
    fun ⟨hu, hopt⟩ ↦ ⟨((M.isLPPrimalFeasible_iff_abs u _).mp hu).1, fun u' hu' ↦ ?_⟩⟩
  · rw [M.lpPrimalObj_absTangentLift]
    exact (hmin u' ((M.isLPPrimalFeasible_iff_abs u' v').mp hv').1).trans
      (M.primalEnergy_le_lpPrimalObj hs g hv')
  · have h' := hopt u' (M.absTangentLift u')
      ((M.isLPPrimalFeasible_iff_abs u' _).mpr ⟨hu', fun _ ↦ le_rfl⟩)
    rwa [M.lpPrimalObj_absTangentLift, M.lpPrimalObj_absTangentLift] at h'

/-- External boundary load resultant on each cell $c$. -/
def bdryCellForce [DecidableEq Edge] [DecidableEq Cell]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c : Cell) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ e ∈ M.boundaryEdges, if M.bdryCell e = c then M.edgeLen e • M.edgeAvgLoad g e else 0

/-- Definitional unfolding of `bdryCellForce`. -/
theorem bdryCellForce_def [DecidableEq Edge] [DecidableEq Cell]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (c : Cell) : M.bdryCellForce g c =
    ∑ e ∈ M.boundaryEdges, if M.bdryCell e = c then M.edgeLen e • M.edgeAvgLoad g e else 0 := rfl

/-- Total sum of `bdryCellForce` over all cells equals the net boundary load. -/
theorem sum_bdryCellForce [DecidableEq Edge] [DecidableEq Cell]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ∑ c : Cell, M.bdryCellForce g c =
      ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e := by
  simp_rw [bdryCellForce_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- Repaired Lagrangian dual feasibility with zero-mean multiplier $\mu \in \mathbb{R}^2$. -/
def IsLagrangianDualFeasible [DecidableEq Edge] [DecidableEq Cell] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f : M.EdgeForce) (μ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ e : M.interiorEdges, (f e).1 ≤ 0) ∧
    (∀ e : M.interiorEdges, |(f e).2| ≤ s_T * M.edgeLen e.1) ∧
    (∀ c : Cell, internalEquilibriumMap M f c + M.bdryCellForce g c + μ = 0)

/-- Definitional unfolding of `IsLagrangianDualFeasible`. -/
theorem isLagrangianDualFeasible_def [DecidableEq Edge] [DecidableEq Cell] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (f : M.EdgeForce) (μ : EuclideanSpace ℝ (Fin 2)) : M.IsLagrangianDualFeasible s_T g f μ =
    ((∀ e : M.interiorEdges, (f e).1 ≤ 0) ∧
      (∀ e : M.interiorEdges, |(f e).2| ≤ s_T * M.edgeLen e.1) ∧
      (∀ c : Cell, internalEquilibriumMap M f c + M.bdryCellForce g c + μ = 0)) := rfl

/-- Under zero net boundary load on a nonempty mesh, any Lagrangian dual feasible multiplier $\mu$
vanishes identically. -/
theorem IsLagrangianDualFeasible.mu_eq_zero_of_netLoad_zero [DecidableEq Edge] [DecidableEq Cell]
    [Nonempty Cell] {s_T : ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hnet : ∑ e ∈ M.boundaryEdges, M.edgeLen e • M.edgeAvgLoad g e = 0)
    {f : M.EdgeForce} {μ : EuclideanSpace ℝ (Fin 2)}
    (hdual : M.IsLagrangianDualFeasible s_T g f μ) : μ = 0 := by
  have hsum : ∑ c : Cell, (internalEquilibriumMap M f c + M.bdryCellForce g c + μ) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ hdual.2.2 c
  simp only [Finset.sum_add_distrib, sum_internalEquilibriumMap_eq_zero, sum_bdryCellForce,
    hnet, zero_add, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma edgeForcePairing_eq_neg_sum_internalEquilibrium [DecidableEq Cell]
    (f : M.EdgeForce) (u : M.CellDisp) :
    M.edgeForcePairing f u = - ∑ c : Cell, ⟪internalEquilibriumMap M f c, u c⟫_ℝ := by
  simp_rw [internalEquilibriumMap_apply, sum_inner]
  rw [Finset.sum_comm, edgeForcePairing_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : M.minusCell e.1 ≠ M.plusCell e.1 := M.minusCell_ne_plusCell e.1 e.2
  set F : EuclideanSpace ℝ (Fin 2) := (f e).1 • M.edgeNormal e.1 + (f e).2 • M.edgeTangent e.1
  have hsplit : ∀ c : Cell,
      ⟪if c = M.minusCell e.1 then F else if c = M.plusCell e.1 then -F else 0, u c⟫_ℝ =
        (if c = M.minusCell e.1 then ⟪F, u c⟫_ℝ else 0) +
          (if c = M.plusCell e.1 then -⟪F, u c⟫_ℝ else 0) := fun c ↦ by
    by_cases hm : c = M.minusCell e.1
    · subst hm; simp [hne]
    · by_cases hp : c = M.plusCell e.1
      · subst hp; simp [hm]
      · simp [hm, hp]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show ⟪F, u (M.minusCell e.1)⟫_ℝ + -⟪F, u (M.plusCell e.1)⟫_ℝ = -⟪F, M.edgeJump e.1 u⟫_ℝ by
      rw [edgeJump_apply, inner_sub_right]; ring]
  simp only [F, inner_add_left, real_inner_smul_left, real_inner_comm (M.edgeNormal e.1),
    real_inner_comm (M.edgeTangent e.1)]; ring

private lemma externalWork_eq_sum_bdryCellForce [DecidableEq Edge] [DecidableEq Cell]
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) :
    M.externalWork g u = ∑ c : Cell, ⟪M.bdryCellForce g c, u c⟫_ℝ := by
  simp_rw [externalWork_def, bdryCellForce_def, sum_inner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hterm : ∀ c : Cell,
      ⟪if M.bdryCell e = c then M.edgeLen e • M.edgeAvgLoad g e else 0, u c⟫_ℝ =
        if c = M.bdryCell e then M.edgeLen e * ⟪M.edgeAvgLoad g e, M.bdryReconstruct e u⟫_ℝ
        else 0 := fun c ↦ by
    split_ifs with h1 h2 h3
    · subst h1; simp [real_inner_smul_left]
    · exact (h2 h1.symm).elim
    · exact (h1 h3.symm).elim
    · simp
  simp_rw [hterm]; simp [Finset.sum_ite_eq']

/-- Exact primal-dual Lagrangian gap identity for arbitrary `(u, f, μ)`. -/
theorem primalEnergy_gap_identity [DecidableEq Edge] [DecidableEq Cell] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (f : M.EdgeForce)
    (μ : EuclideanSpace ℝ (Fin 2)) (u : M.CellDisp) : M.primalEnergy s_T g u =
    (∑ e ∈ M.interiorEdges.attach,
      ((s_T * M.edgeLen e.1 * |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| -
          (f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ) -
        (f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ)) -
      (∑ c : Cell, ⟪internalEquilibriumMap M f c + M.bdryCellForce g c + μ, u c⟫_ℝ) +
      ⟪μ, ∑ c : Cell, u c⟫_ℝ := by
  have hp : ∑ e ∈ M.interiorEdges, M.pairEnergy s_T e u =
      ∑ e ∈ M.interiorEdges.attach,
        s_T * M.edgeLen e.1 * |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| := by
    rw [← Finset.sum_attach M.interiorEdges (fun e ↦ M.pairEnergy s_T e u)]; rfl
  have hsum_cells :
      (∑ c : Cell, ⟪internalEquilibriumMap M f c + M.bdryCellForce g c + μ, u c⟫_ℝ) =
        -M.edgeForcePairing f u + M.externalWork g u + ⟪μ, ∑ c : Cell, u c⟫_ℝ := by
    simp only [inner_add_left, Finset.sum_add_distrib, ← inner_sum]
    rw [M.edgeForcePairing_eq_neg_sum_internalEquilibrium, M.externalWork_eq_sum_bdryCellForce]
    ring
  rw [primalEnergy_def, hp, hsum_cells, edgeForcePairing_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- Repaired Weak Duality: if `(f, μ)` is Lagrangian dual feasible and `u` is primal feasible, then
`0 ≤ M.primalEnergy s_T g u`. -/
theorem weak_duality_primalEnergy [DecidableEq Edge] [DecidableEq Cell] {s_T : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {f : M.EdgeForce}
    {μ : EuclideanSpace ℝ (Fin 2)} (hdual : M.IsLagrangianDualFeasible s_T g f μ)
    {u : M.CellDisp} (hu : M.IsPrimalFeasible u) : 0 ≤ M.primalEnergy s_T g u := by
  rw [M.primalEnergy_gap_identity s_T g f μ u,
    show ∑ c : Cell, ⟪internalEquilibriumMap M f c + M.bdryCellForce g c + μ, u c⟫_ℝ = 0 from
      Finset.sum_eq_zero fun c _ ↦ by rw [hdual.2.2 c, inner_zero_left],
    show ⟪μ, ∑ c : Cell, u c⟫_ℝ = 0 from by rw [show ∑ c : Cell, u c = 0 from hu.2,
      inner_zero_right], sub_zero, add_zero]
  refine Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr ?_
  have hab : |(f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| ≤
      s_T * M.edgeLen e.1 * |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdual.2.1 e) (abs_nonneg _)
  linarith [(abs_le.mp hab).2, mul_nonpos_of_nonpos_of_nonneg (hdual.1 e) (hu.1 e.1 e.2)]

/-- Weak duality for the primal linear program. -/
theorem weak_duality_lpPrimalObj [DecidableEq Edge] [DecidableEq Cell] {s_T : ℝ} (hs : 0 ≤ s_T)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {f : M.EdgeForce}
    {μ : EuclideanSpace ℝ (Fin 2)} (hdual : M.IsLagrangianDualFeasible s_T g f μ)
    {u : M.CellDisp} {v : M.interiorEdges → ℝ} (hfeas : M.IsLPPrimalFeasible u v) :
    0 ≤ M.lpPrimalObj s_T g u v :=
  (M.weak_duality_primalEnergy hdual ((M.isLPPrimalFeasible_iff_abs u v).mp hfeas).1).trans
    (M.primalEnergy_le_lpPrimalObj hs g hfeas)

private lemma inner_tangential_edgeForce (f : M.EdgeForce) (u : M.CellDisp) (e : M.interiorEdges) :
    ‖-tangentialVec (M.edgeNormal e.1) (M.edgeJump e.1 u)‖ =
      |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| ∧
    ⟪(f e).2 • M.edgeTangent e.1, -tangentialVec (M.edgeNormal e.1) (M.edgeJump e.1 u)⟫_ℝ =
      -(f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ := by
  refine ⟨by rw [norm_neg, norm_tangentialVec (M.norm_edgeNormal e.1), ← edgeTangent_def], ?_⟩
  rw [tangentialVec_eq_inner_quarterTurn_smul (M.norm_edgeNormal e.1), ← edgeTangent_def,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    M.norm_edgeTangent, one_pow, mul_one]; ring

/-- Complementary slackness characterization: for feasible `u` and dual `(f, μ)`,
`M.primalEnergy s_T g u = 0` holds iff every internal edge satisfies `IsKinematicContact` and
`SatisfiesTrescaCriterion` (with sign flip $-\mathbf{u}_{\mathbf{t}}$ on $c_-$). -/
theorem primalEnergy_eq_zero_iff_complementarity [DecidableEq Edge] [DecidableEq Cell]
    {s_T : ℝ} (hs : 0 ≤ s_T) {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f : M.EdgeForce} {μ : EuclideanSpace ℝ (Fin 2)}
    (hdual : M.IsLagrangianDualFeasible s_T g f μ) {u : M.CellDisp} (hu : M.IsPrimalFeasible u) :
    M.primalEnergy s_T g u = 0 ↔
      ∀ e : M.interiorEdges,
        IsKinematicContact (-⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ) ((f e).1) ∧
        SatisfiesTrescaCriterion (s_T * M.edgeLen e.1)
          (-tangentialVec (M.edgeNormal e.1) (M.edgeJump e.1 u))
          ((f e).2 • M.edgeTangent e.1) := by
  have ht_ge : ∀ e : M.interiorEdges, 0 ≤ s_T * M.edgeLen e.1 *
      |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| -
      (f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ := fun e ↦ by
    have hab : |(f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| ≤
        s_T * M.edgeLen e.1 * |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdual.2.1 e) (abs_nonneg _)
    linarith [(abs_le.mp hab).2]
  have hterm_nonneg : ∀ e ∈ M.interiorEdges.attach,
      0 ≤ (s_T * M.edgeLen e.1 * |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| -
          (f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ) -
        (f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ := fun e _ ↦
    sub_nonneg.mpr
      (by linarith [ht_ge e, mul_nonpos_of_nonpos_of_nonneg (hdual.1 e) (hu.1 e.1 e.2)])
  have hgap : M.primalEnergy s_T g u =
      ∑ e ∈ M.interiorEdges.attach,
        ((s_T * M.edgeLen e.1 * |⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ| -
            (f e).2 * ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ) -
          (f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ) := by
    rw [M.primalEnergy_gap_identity s_T g f μ u,
      show ∑ c : Cell, ⟪internalEquilibriumMap M f c + M.bdryCellForce g c + μ, u c⟫_ℝ = 0 from
        Finset.sum_eq_zero fun c _ ↦ by rw [hdual.2.2 c, inner_zero_left],
      show ⟪μ, ∑ c : Cell, u c⟫_ℝ = 0 from by rw [show ∑ c : Cell, u c = 0 from hu.2,
        inner_zero_right], sub_zero, add_zero]
  rw [hgap, Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · have he := h e (Finset.mem_attach _ _)
    have hn_le : (f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hdual.1 e) (hu.1 e.1 e.2)
    have hn0 : (f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ = 0 := by linarith [ht_ge e]
    refine ⟨⟨neg_nonpos.mpr (hu.1 e.1 e.2), hdual.1 e, by rw [mul_neg, hn0, neg_zero]⟩, ?_⟩
    rw [satisfiesTrescaCriterion_iff_subdiff (mul_nonneg hs (M.edgeLen_pos e.1).le),
      (M.inner_tangential_edgeForce f u e).1, (M.inner_tangential_edgeForce f u e).2]
    exact ⟨by rw [norm_smul, Real.norm_eq_abs, M.norm_edgeTangent, mul_one]; exact hdual.2.1 e,
      by linarith [ht_ge e]⟩
  · obtain ⟨hkin, htres⟩ := h e
    rw [satisfiesTrescaCriterion_iff_subdiff (mul_nonneg hs (M.edgeLen_pos e.1).le),
      (M.inner_tangential_edgeForce f u e).1, (M.inner_tangential_edgeForce f u e).2] at htres
    have hn0 : (f e).1 * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ = 0 := by
      have := hkin.2.2; rw [mul_neg, neg_eq_zero] at this; exact this
    linarith [htres.2]

private abbrev LPPrimIdx (Cell J : Type*) := (Cell × Fin 2) ⊕ J
private abbrev LPConstrIdx (J : Type*) := J ⊕ J ⊕ J ⊕ Fin 2 ⊕ Fin 2

private def lpMatrix [DecidableEq Edge] [DecidableEq Cell] :
    Matrix (LPConstrIdx M.interiorEdges) (LPPrimIdx Cell M.interiorEdges) ℝ :=
  Matrix.of fun r j ↦ match r, j with
    | .inl e, .inl (c, k) => (if c = M.plusCell e.1 then (1 : ℝ)
        else if c = M.minusCell e.1 then -1 else 0) * M.edgeNormal e.1 k
    | .inl _, .inr _ => 0
    | .inr (.inl e), .inl (c, k) => -((if c = M.plusCell e.1 then (1 : ℝ)
        else if c = M.minusCell e.1 then -1 else 0) * M.edgeTangent e.1 k)
    | .inr (.inl e), .inr e' => if e = e' then 1 else 0
    | .inr (.inr (.inl e)), .inl (c, k) => (if c = M.plusCell e.1 then (1 : ℝ)
        else if c = M.minusCell e.1 then -1 else 0) * M.edgeTangent e.1 k
    | .inr (.inr (.inl e)), .inr e' => if e = e' then 1 else 0
    | .inr (.inr (.inr (.inl k))), .inl (_, k') => if k = k' then 1 else 0
    | .inr (.inr (.inr (.inl _))), .inr _ => 0
    | .inr (.inr (.inr (.inr k))), .inl (_, k') => if k = k' then -1 else 0
    | .inr (.inr (.inr (.inr _))), .inr _ => 0

private def lpCost [DecidableEq Edge] [DecidableEq Cell] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    LPPrimIdx Cell M.interiorEdges → ℝ
  | .inl (c, k) => -(M.bdryCellForce g c k)
  | .inr e => s_T * M.edgeLen e.1

private def lpEncode (u : M.CellDisp) (v : M.interiorEdges → ℝ) :
    LPPrimIdx Cell M.interiorEdges → ℝ
  | .inl (c, k) => u c k
  | .inr e => v e

private def lpDecodeDisp (x : LPPrimIdx Cell M.interiorEdges → ℝ) : M.CellDisp :=
  WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun k ↦ x (.inl (c, k))

private def lpDecodeV (x : LPPrimIdx Cell M.interiorEdges → ℝ) : M.interiorEdges → ℝ :=
  fun e ↦ x (.inr e)

private lemma lp_dotProduct_eq [DecidableEq Edge] [DecidableEq Cell] (s_T : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : M.CellDisp) (v : M.interiorEdges → ℝ) :
    M.lpCost s_T g ⬝ᵥ M.lpEncode u v = M.lpPrimalObj s_T g u v := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : (∑ c : Cell, ∑ k : Fin 2, -(M.bdryCellForce g c k) * u c k) =
      -M.externalWork g u := by
    rw [M.externalWork_eq_sum_bdryCellForce, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  simp only [lpCost, lpEncode, h1, show (∑ e : M.interiorEdges, s_T * M.edgeLen e.1 * v e) =
    ∑ e ∈ M.interiorEdges.attach, s_T * M.edgeLen e.1 * v e from by simp, lpPrimalObj_def]; ring

private lemma lpMatrix_mulVec_eval [DecidableEq Edge] [DecidableEq Cell]
    (x : LPPrimIdx Cell M.interiorEdges → ℝ) :
    (∀ e : M.interiorEdges, (M.lpMatrix *ᵥ x) (.inl e) =
        ⟪M.edgeJump e.1 (M.lpDecodeDisp x), M.edgeNormal e.1⟫_ℝ) ∧
    (∀ e : M.interiorEdges, (M.lpMatrix *ᵥ x) (.inr (.inl e)) =
        M.lpDecodeV x e - ⟪M.edgeJump e.1 (M.lpDecodeDisp x), M.edgeTangent e.1⟫_ℝ) ∧
    (∀ e : M.interiorEdges, (M.lpMatrix *ᵥ x) (.inr (.inr (.inl e))) =
        M.lpDecodeV x e + ⟪M.edgeJump e.1 (M.lpDecodeDisp x), M.edgeTangent e.1⟫_ℝ) ∧
    (∀ k : Fin 2, (M.lpMatrix *ᵥ x) (.inr (.inr (.inr (.inl k)))) =
        (∑ c : Cell, M.lpDecodeDisp x c) k) ∧
    (∀ k : Fin 2, (M.lpMatrix *ᵥ x) (.inr (.inr (.inr (.inr k)))) =
        -((∑ c : Cell, M.lpDecodeDisp x c) k)) := by
  have himp : ∀ (e : M.interiorEdges) (w : EuclideanSpace ℝ (Fin 2)),
      (∑ c : Cell, ∑ k : Fin 2, (if c = M.plusCell e.1 then (1 : ℝ)
        else if c = M.minusCell e.1 then -1 else 0) * w k * x (.inl (c, k))) =
        ⟪M.edgeJump e.1 (M.lpDecodeDisp x), w⟫_ℝ := fun e w ↦ by
    have hne : M.minusCell e.1 ≠ M.plusCell e.1 := M.minusCell_ne_plusCell e.1 e.2
    have hsplit : ∀ c : Cell,
        (∑ k : Fin 2, (if c = M.plusCell e.1 then (1 : ℝ) else
            if c = M.minusCell e.1 then -1 else 0) * w k * x (.inl (c, k))) =
          (if c = M.plusCell e.1 then (∑ k : Fin 2, w k * x (.inl (c, k))) else 0) +
            (if c = M.minusCell e.1 then -(∑ k : Fin 2, w k * x (.inl (c, k))) else 0) := by
      intro c; by_cases hp : c = M.plusCell e.1
      · subst hp; simp [hne.symm]
      · by_cases hm : c = M.minusCell e.1
        · subst hm; simp [hp, Finset.sum_neg_distrib]
        · simp [hp, hm]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [edgeJump_apply, inner_sub_left]
    simp only [lpDecodeDisp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sub_eq_add_neg]
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero]
    exact himp e (M.edgeNormal e.1)
  · simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, neg_mul, Finset.sum_neg_distrib]
    rw [himp e (M.edgeTangent e.1)]; simp [lpDecodeV]; ring
  · simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    rw [himp e (M.edgeTangent e.1)]; simp [lpDecodeV]; ring
  · simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; simp [lpDecodeDisp, Finset.sum_apply]
  · simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
    simp [lpDecodeDisp, Finset.sum_apply]

private lemma lp_feasible_iff [DecidableEq Edge] [DecidableEq Cell]
    (x : LPPrimIdx Cell M.interiorEdges → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible M.lpMatrix 0 x ↔
      M.IsLPPrimalFeasible (M.lpDecodeDisp x) (M.lpDecodeV x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := M.lpMatrix_mulVec_eval x
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]; constructor
  · intro hx
    refine ⟨fun e he ↦ by simpa [h1 ⟨e, he⟩] using hx (.inl ⟨e, he⟩), fun e ↦ ⟨?_, ?_⟩, ?_⟩
    · have h := hx (.inr (.inl e)); rw [h2 e] at h; change 0 ≤ _ at h; linarith
    · have h := hx (.inr (.inr (.inl e))); rw [h3 e] at h; change 0 ≤ _ at h; linarith
    · ext k
      have hk1 := hx (.inr (.inr (.inr (.inl k)))); rw [h4 k] at hk1
      have hk2 := hx (.inr (.inr (.inr (.inr k)))); rw [h5 k] at hk2
      change 0 ≤ _ at hk1 hk2; simp only [PiLp.zero_apply]; linarith
  · rintro ⟨hnon, htan, hmean⟩ (e | e | e | k | k)
    · rw [h1 e]; exact hnon e.1 e.2
    · rw [h2 e]; change 0 ≤ _; linarith [(htan e).1]
    · rw [h3 e]; change 0 ≤ _; linarith [(htan e).2]
    · rw [h4 k, hmean]; simp
    · rw [h5 k, hmean]; simp

/-- **Strong LP / Farkas Duality**: for $0 \le s_T$, `primalEnergy M s_T g` is bounded below on
`{u | M.IsPrimalFeasible u}` iff there exists `(f, μ)` satisfying `M.IsLagrangianDualFeasible`. -/
theorem bddBelow_primalEnergy_iff_exists_isLagrangianDualFeasible [DecidableEq Edge]
    [DecidableEq Cell] {s_T : ℝ} (hs : 0 ≤ s_T)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    BddBelow (M.primalEnergy s_T g '' {u : M.CellDisp | M.IsPrimalFeasible u}) ↔
      ∃ (f : M.EdgeForce) (μ : EuclideanSpace ℝ (Fin 2)),
        M.IsLagrangianDualFeasible s_T g f μ := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨f, μ, hdual⟩ ↦ ⟨0, fun _ ⟨u, hu, heq⟩ ↦
    heq ▸ M.weak_duality_primalEnergy hdual hu⟩⟩
  have hbound : ∀ u, M.IsPrimalFeasible u → 0 ≤ M.primalEnergy s_T g u := by
    intro u hu; obtain ⟨B, hB⟩ := hbdd; by_contra hneg; push Not at hneg
    let t : ℝ := max 1 ((B - 1) / M.primalEnergy s_T g u)
    have ht_nonneg : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
    have hB_le : B ≤ M.primalEnergy s_T g (t • u) := hB ⟨t • u,
      ⟨M.isNonInterpenetrating_smul hu.1 ht_nonneg, by
        change ∑ c : Cell, (t • u) c = 0
        simp [PiLp.smul_apply, ← Finset.smul_sum, show ∑ c : Cell, u c = 0 from hu.2]⟩, rfl⟩
    rw [M.primalEnergy_smul_of_nonneg s_T g ht_nonneg] at hB_le
    have hmul := mul_le_mul_of_nonpos_right
      (le_max_right (1 : ℝ) ((B - 1) / M.primalEnergy s_T g u)) hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
  have hlp_bound : ∀ x : LPPrimIdx Cell M.interiorEdges → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible M.lpMatrix 0 x →
      0 ≤ M.lpCost s_T g ⬝ᵥ x := fun x hx ↦ by
    have hfeas := (M.lp_feasible_iff x).mp hx
    rw [show x = M.lpEncode (M.lpDecodeDisp x) (M.lpDecodeV x) from by
      ext i; rcases i with ⟨c, k⟩ | e <;> rfl, M.lp_dotProduct_eq]
    exact (hbound _ ((M.isLPPrimalFeasible_iff_abs _ _).mp hfeas).1).trans
      (M.primalEnergy_le_lpPrimalObj hs g hfeas)
  have hlp_feas : ∃ x : LPPrimIdx Cell M.interiorEdges → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible M.lpMatrix 0 x := by
    have hdec0 : M.lpDecodeDisp (M.lpEncode 0 0) = 0 := rfl
    have hdecv0 : M.lpDecodeV (M.lpEncode 0 0) = 0 := rfl
    refine ⟨M.lpEncode 0 0, (M.lp_feasible_iff _).mpr ?_⟩
    rw [hdec0, hdecv0]
    exact ⟨M.isNonInterpenetrating_zero, fun _ ↦ by simp [edgeJump_apply],
      by simp [hasZeroMeanDisp_def]⟩
  obtain ⟨y, hy, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le
      hlp_feas hlp_bound
  let f : M.EdgeForce := fun e ↦ (-y (.inl e), y (.inr (.inl e)) - y (.inr (.inr (.inl e))))
  let μ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun k ↦ y (.inr (.inr (.inr (.inl k)))) - y (.inr (.inr (.inr (.inr k))))
  have hdual_pair : ∀ (u : M.CellDisp) (v : M.interiorEdges → ℝ),
      (∑ e : M.interiorEdges, (y (.inr (.inl e)) + y (.inr (.inr (.inl e)))) * v e) -
          M.edgeForcePairing f u + ⟪μ, ∑ c : Cell, u c⟫_ℝ = M.lpPrimalObj s_T g u v := by
    intro u v
    have hdot : y ⬝ᵥ (M.lpMatrix *ᵥ M.lpEncode u v) = M.lpPrimalObj s_T g u v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy.1, M.lp_dotProduct_eq]
    obtain ⟨h1, h2, h3, h4, h5⟩ := M.lpMatrix_mulVec_eval (M.lpEncode u v)
    have h1' : ∀ e, (M.lpMatrix *ᵥ M.lpEncode u v) (.inl e) =
      ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ := h1
    have h2' : ∀ e, (M.lpMatrix *ᵥ M.lpEncode u v) (.inr (.inl e)) =
      v e - ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ := h2
    have h3' : ∀ e, (M.lpMatrix *ᵥ M.lpEncode u v) (.inr (.inr (.inl e))) =
      v e + ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ := h3
    have h4' : ∀ k, (M.lpMatrix *ᵥ M.lpEncode u v) (.inr (.inr (.inr (.inl k)))) =
      (∑ c : Cell, u c) k := h4
    have h5' : ∀ k, (M.lpMatrix *ᵥ M.lpEncode u v) (.inr (.inr (.inr (.inr k)))) =
      -((∑ c : Cell, u c) k) := h5
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at hdot; simp_rw [h1', h2', h3', h4', h5'] at hdot
    have hpair : M.edgeForcePairing f u = ∑ e : M.interiorEdges,
        (-y (.inl e) * ⟪M.edgeJump e.1 u, M.edgeNormal e.1⟫_ℝ +
          (y (.inr (.inl e)) - y (.inr (.inr (.inl e)))) *
            ⟪M.edgeJump e.1 u, M.edgeTangent e.1⟫_ℝ) := by
      rw [edgeForcePairing_def, ← Finset.univ_eq_attach]
    have hmu : ⟪μ, ∑ c : Cell, u c⟫_ℝ = ∑ k : Fin 2,
        (y (.inr (.inr (.inr (.inl k)))) - y (.inr (.inr (.inr (.inr k))))) *
          (∑ c : Cell, u c) k := by
      simp only [μ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← hdot, hpair, hmu]; simp_rw [add_mul, sub_mul, mul_add, mul_sub, mul_neg, neg_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; abel
  refine ⟨f, μ, fun e ↦ neg_nonpos.mpr (hy.2 (.inl e)), fun e ↦ ?_, fun c ↦ ?_⟩
  · have h := hdual_pair 0 (Pi.single e (1 : ℝ))
    simp only [edgeForcePairing_zero_right, sub_zero, Finset.sum_const_zero, inner_zero_right,
      add_zero, lpPrimalObj_def, externalWork_def, bdryReconstruct_apply, PiLp.zero_apply,
      mul_zero] at h
    have hL : (∑ e' : M.interiorEdges, (y (.inr (.inl e')) + y (.inr (.inr (.inl e')))) *
        (Pi.single e (1 : ℝ) : M.interiorEdges → ℝ) e') =
        y (.inr (.inl e)) + y (.inr (.inr (.inl e))) := by
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp
    have hR : (∑ e' ∈ M.interiorEdges.attach, s_T * M.edgeLen e'.1 *
        (Pi.single e (1 : ℝ) : M.interiorEdges → ℝ) e') = s_T * M.edgeLen e.1 := by
      rw [← Finset.univ_eq_attach, Finset.sum_eq_single e
        (fun e' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp
    rw [hL, hR] at h
    exact abs_le.mpr ⟨by linarith [hy.2 (.inr (.inl e)), hy.2 (.inr (.inr (.inl e)))],
      by linarith [hy.2 (.inr (.inl e)), hy.2 (.inr (.inr (.inl e)))]⟩
  · let r : Cell → EuclideanSpace ℝ (Fin 2) :=
      fun c' ↦ internalEquilibriumMap M f c' + M.bdryCellForce g c' + μ
    let u : M.CellDisp := WithLp.toLp 2 fun c' ↦ if c' = c then r c else 0
    have h := hdual_pair u 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, lpPrimalObj_def,
      M.edgeForcePairing_eq_neg_sum_internalEquilibrium, M.externalWork_eq_sum_bdryCellForce,
      inner_sum] at h
    have hsum0 : ∑ c' : Cell, ⟪r c', u c'⟫_ℝ = 0 := by
      simp only [r, inner_add_left, Finset.sum_add_distrib]; linarith
    have hsq : ⟪r c, r c⟫_ℝ = 0 := by
      simpa [u, apply_ite (inner ℝ (r _))] using hsum0
    exact inner_self_eq_zero.mp hsq

private lemma edgeLen_fourCell_val (e : Fin 12) : fourCellSquareMesh.edgeLen e = 2⁻¹ := by
  have hs : fourCellSquareMesh.edgeStart =
      ![!₂[2⁻¹, 0], !₂[2⁻¹, 2⁻¹], !₂[0, 2⁻¹], !₂[2⁻¹, 2⁻¹],
        !₂[0, 0], !₂[0, 2⁻¹], !₂[2⁻¹, 0], !₂[1, 0], !₂[2⁻¹, 1], !₂[0, 1], !₂[1, 2⁻¹],
        !₂[1, 1]] := rfl
  have he : fourCellSquareMesh.edgeEnd =
      ![!₂[2⁻¹, 2⁻¹], !₂[2⁻¹, 1], !₂[2⁻¹, 2⁻¹], !₂[1, 2⁻¹],
        !₂[2⁻¹, 0], !₂[0, 0], !₂[1, 0], !₂[1, 2⁻¹], !₂[0, 1], !₂[0, 2⁻¹], !₂[1, 1],
        !₂[2⁻¹, 1]] := rfl
  rw [edgeLen_def]; refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sq_sqrt (by positivity), hs, he]
  fin_cases e <;> norm_num

private lemma internalEquilibriumMap_fourCell (f : fourCellSquareMesh.EdgeForce) (c : Fin 4) :
    internalEquilibriumMap fourCellSquareMesh f c = match c with
      | 0 => !₂[(f ⟨0, by decide⟩).1 - (f ⟨2, by decide⟩).2,
                (f ⟨0, by decide⟩).2 + (f ⟨2, by decide⟩).1]
      | 1 => !₂[-(f ⟨0, by decide⟩).1 - (f ⟨3, by decide⟩).2,
                -(f ⟨0, by decide⟩).2 + (f ⟨3, by decide⟩).1]
      | 2 => !₂[(f ⟨1, by decide⟩).1 + (f ⟨2, by decide⟩).2,
                (f ⟨1, by decide⟩).2 - (f ⟨2, by decide⟩).1]
      | 3 => !₂[-(f ⟨1, by decide⟩).1 + (f ⟨3, by decide⟩).2,
                -(f ⟨1, by decide⟩).2 - (f ⟨3, by decide⟩).1] := by
  have hm : fourCellSquareMesh.minusCell = ![0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have hp : fourCellSquareMesh.plusCell = ![1, 3, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have hn : fourCellSquareMesh.edgeNormal =
      ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[0, 1],
        !₂[0, -1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[1, 0],
        !₂[0, 1]] := rfl
  rw [internalEquilibriumMap_apply, ← Finset.univ_eq_attach]
  have huniv : (Finset.univ : Finset fourCellSquareMesh.interiorEdges) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    fin_cases e <;> first | decide | exact False.elim ((by revert he; decide) : False)
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases c <;> ext k <;> fin_cases k <;>
    simp [edgeTangent_def, quarterTurn_eq, hm, hp, hn]; all_goals ring

/-- Under homogeneous compression `-unitSquareOutwardNormal` with $s_T = 1$ on `fourCellSquareMesh`,
the dual problem admits non-unique equilibria: both `f_unif = (-1/2, 0)` and a sparse
force-chain state `f_sparse` vanishing identically on edge `0` while mobilizing the Tresca limit
$\pm 1/2$ on edges `2, 3`. -/
theorem exists_distinct_dual_fourCell_homogeneousCompression :
    let f_unif : fourCellSquareMesh.EdgeForce := fun _ ↦ (-2⁻¹, 0)
    let f_sparse : fourCellSquareMesh.EdgeForce := fun e ↦ match e.1 with
      | 0 => (0, 0) | 1 => (-1, 0) | 2 => (-2⁻¹, 2⁻¹) | 3 => (-2⁻¹, -2⁻¹) | _ => (0, 0)
    f_unif ≠ f_sparse ∧ (f_sparse ⟨0, by decide⟩ = (0, 0)) ∧
      fourCellSquareMesh.IsLagrangianDualFeasible 1 (-unitSquareOutwardNormal) f_unif 0 ∧
      fourCellSquareMesh.IsLagrangianDualFeasible 1 (-unitSquareOutwardNormal) f_sparse 0 := by
  intro f_unif f_sparse
  have hbdry_eq : fourCellSquareMesh.boundaryEdges = {4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have hbdry_force : ∀ c : Fin 4,
      fourCellSquareMesh.bdryCellForce (-unitSquareOutwardNormal) c = match c with
        | 0 => !₂[2⁻¹, 2⁻¹] | 1 => !₂[-2⁻¹, 2⁻¹] | 2 => !₂[2⁻¹, -2⁻¹] | 3 => !₂[-2⁻¹, -2⁻¹] := by
    intro c
    have hbc : fourCellSquareMesh.bdryCell = ![0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3] := rfl
    have hn : fourCellSquareMesh.edgeNormal =
        ![!₂[1, 0], !₂[1, 0], !₂[0, 1], !₂[0, 1],
          !₂[0, -1], !₂[-1, 0], !₂[0, -1], !₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[1, 0],
          !₂[0, 1]] := rfl
    have hsum : fourCellSquareMesh.bdryCellForce (-unitSquareOutwardNormal) c =
        ∑ e ∈ ({4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12)),
          if fourCellSquareMesh.bdryCell e = c then (2⁻¹ : ℝ) • (-fourCellSquareMesh.edgeNormal e)
          else 0 := by
      rw [bdryCellForce_def, hbdry_eq]; refine Finset.sum_congr rfl fun e he ↦ ?_
      have hmem : e ∈ fourCellSquareMesh.boundaryEdges := by rw [hbdry_eq]; exact he
      by_cases hc : fourCellSquareMesh.bdryCell e = c
      · simp [hc, edgeLen_fourCell_val e, edgeAvgLoad_neg_unitSquareOutwardNormal_fourCell e hmem]
      · simp [hc]
    rw [hsum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hbc, hn]
    fin_cases c <;> ext k <;> fin_cases k <;> simp
  refine ⟨fun heq ↦ by have h := congrFun heq ⟨0, by decide⟩; norm_num [f_unif, f_sparse] at h,
    rfl, ⟨fun _ ↦ by norm_num, fun e ↦ by rw [edgeLen_fourCell_val e.1]; norm_num [f_unif],
      fun c ↦ ?_⟩,
    ⟨fun ⟨e, _⟩ ↦ ?_, fun ⟨e, _⟩ ↦ ?_, fun c ↦ ?_⟩⟩
  · rw [internalEquilibriumMap_fourCell, hbdry_force c]
    fin_cases c <;> ext k <;> fin_cases k <;> simp [f_unif]
  · fin_cases e <;> norm_num [f_sparse]
  · rw [edgeLen_fourCell_val e]; fin_cases e <;> norm_num [f_sparse]
  · rw [internalEquilibriumMap_fourCell, hbdry_force c]
    fin_cases c <;> ext k <;> fin_cases k <;> simp [f_sparse]; all_goals norm_num

end PolygonalPackingMesh

end

end Papers.arxiv_2510_13021

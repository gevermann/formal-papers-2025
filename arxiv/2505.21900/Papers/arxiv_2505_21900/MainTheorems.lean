module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21900.AsymptoticLimit
public import Papers.arxiv_2505_21900.ReactionNetwork

import PaperLib.Geometry.RealAlgebraic.OneDim
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Ubiquity and Algebraic Characterization of Asymptotic ACR

This module formalizes the main theorems of Hong, Rojas La Luz, and Craciun, *Asymptotic
Robustness in Biochemical Systems* (`arXiv:2505.21900`), under standard Lean axioms, proving that
dose-response curves of rational reaction systems are eventually continuous real algebraic
curves and deducing both the structural ubiquity of asymptotic ACR (Theorem 5.3) and its
leading-coefficient root criterion (Theorem 5.6).

## Main declarations

- `doseResponseCurve_continuousOn_and_poly_eq_zero`: for any rational reaction system with
  well-defined dose-response curves for input `i` at baseline state `x₀`, each species curve
  `lam ↦ doseResponseCurve i j x₀ lam` is continuous on `(lam₁, ∞)` and annihilated by a nonzero
  bivariate polynomial `P(x, lam) = 0` for all sufficiently large `lam`.
- `tendsto_nonneg_of_mem_conservationSupport`: every species `j` in the support of a positive
  conservation law not involving the input species `i` has a finite nonnegative steady-state limit
  as `lam → ∞`.
- `exists_admitsAACRAt_of_positiveConservationLaw`,
  `forall_exists_admitsAACRAt_of_positiveConservationLaw`,
  `ChemicalReactionNetwork.exists_admitsAACRAt_of_positiveConservationLaw`,
  `exists_admitsAACRAt_of_massActionNetwork`: ubiquity of asymptotic ACR, guaranteeing at least
  one species in the support of any positive conservation law not involving `i` exhibits
  asymptotic ACR with respect to `i`.
- `admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`,
  `admitsAACRAt_of_mvPoly_leadingCoeff_eval_zero_ne_zero`,
  `ChemicalReactionNetwork.admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`,
  `admitsAACRAt_of_massActionNetwork_leadingCoeff_eval_zero_ne_zero`: algebraic criterion for
  asymptotic ACR, showing that if `j` belongs to such a conservation law support and `0` is not a
  root of the leading coefficient `q(x)` of `P(x, lam)` in `lam`, then `j` admits asymptotic ACR
  with respect to `i`.

## Source correspondence

From `main_arXiv_251031.tex`:
- Appendix A.1:
  `doseResponseCurve_continuousOn_and_poly_eq_zero` and
  `tendsto_nonneg_of_mem_conservationSupport` formalize the Tarski–Seidenberg semialgebraicity,
  continuity, algebraic curve annihilation, and conservation-bounded convergence of dose-response
  curves.
- Section 5.2 & Appendix A.1:
  `exists_admitsAACRAt_of_positiveConservationLaw`,
  `forall_exists_admitsAACRAt_of_positiveConservationLaw`, and
  `ChemicalReactionNetwork.exists_admitsAACRAt_of_positiveConservationLaw` formalize Theorem 5.3.
- Section 5.2:
  `admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`,
  `admitsAACRAt_of_mvPoly_leadingCoeff_eval_zero_ne_zero`,
  `ChemicalReactionNetwork.admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`,
  `doseResponseCurve_divergesAt_of_forall_nonneg_ne_zero`, and
  `doseResponseCurve_eventually_eq_pos_const_of_natDegree_eq_zero` formalize Theorem 5.6 and
  Remark 5.5.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Semialgebraicity, continuity, and algebraic annihilation of dose-response curves -/

/-- For any rational reaction system `sys` with well-defined dose-response curves for input `i` at
baseline state `x₀`, each coordinate dose-response curve `lam ↦ sys.doseResponseCurve i j x₀ lam`
is eventually continuous on an unbounded ray `(lam₁, ∞)` and satisfies `P(x(lam), lam) = 0` for
some nonzero bivariate polynomial `P : Polynomial (Polynomial ℝ)`. -/
theorem doseResponseCurve_continuousOn_and_poly_eq_zero {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ (lam₁ : ℝ) (P : Polynomial (Polynomial ℝ)), P ≠ 0 ∧
      ContinuousOn (sys.doseResponseCurve i j x₀) (Set.Ioi lam₁) ∧
      ∀ lam > lam₁, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  obtain ⟨lam₀, hlam₀⟩ := (sys.hasWellDefinedDoseResponseAt_iff i x₀).mp hdose
  let dOrth : ℕ := Module.finrank ℝ sys.stoichSubspaceᗮ
  let B : Module.Basis (Fin dOrth) ℝ sys.stoichSubspaceᗮ :=
    Module.finBasis ℝ sys.stoichSubspaceᗮ
  let orthPoly : Fin dOrth → MvPolynomial (Fin (m + 2)) ℝ := fun b ↦
    ∑ r : Fin (m + 1), MvPolynomial.C ((B b : EuclideanSpace ℝ (Fin (m + 1))) r) *
      (MvPolynomial.X r.succ - MvPolynomial.C (x₀ r) -
        if r = i then MvPolynomial.X 0 else 0)
  have horthPoly_eval : ∀ (b : Fin dOrth) (z : Fin (m + 2) → ℝ),
      MvPolynomial.eval z (orthPoly b) =
        ⟪(B b : EuclideanSpace ℝ (Fin (m + 1))),
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (fun r ↦ z r.succ) -
            (x₀ + z 0 • eUnit i)⟫_ℝ := by
    intro b z
    simp only [orthPoly, map_sum, map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    split_ifs with hri <;> simp [hri, sub_add_eq_sub_sub]
  let G : Set (Fin (m + 2) → ℝ) :=
    { z | lam₀ < z 0 ∧
      (∀ k : Fin (m + 1), 0 < z k.succ) ∧
      (∀ k : Fin (m + 1), MvPolynomial.eval (fun r ↦ z r.succ) (sys.den k) ≠ 0) ∧
      (∀ k : Fin (m + 1), MvPolynomial.eval (fun r ↦ z r.succ) (sys.num k) = 0) ∧
      (∀ b : Fin dOrth,
        ⟪(B b : EuclideanSpace ℝ (Fin (m + 1))),
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (fun r ↦ z r.succ) -
            (x₀ + z 0 • eUnit i)⟫_ℝ = 0) }
  have hG_semi : TauCeti.IsSemialgebraic G := by
    have h1 : TauCeti.IsSemialgebraic { z : Fin (m + 2) → ℝ | lam₀ < z 0 } := by
      simpa using TauCeti.isSemialgebraic_eval_lt
        (MvPolynomial.C lam₀ : MvPolynomial (Fin (m + 2)) ℝ) (MvPolynomial.X 0)
    have h2 : TauCeti.IsSemialgebraic
        { z : Fin (m + 2) → ℝ | ∀ k : Fin (m + 1), 0 < z k.succ } := by
      convert TauCeti.IsSemialgebraic.iInter
        (fun k : Fin (m + 1) ↦ TauCeti.isSemialgebraic_eval_pos
          (MvPolynomial.X k.succ : MvPolynomial (Fin (m + 2)) ℝ)) using 1
      ext z
      simp
    have h3 : TauCeti.IsSemialgebraic
        { z : Fin (m + 2) → ℝ |
          ∀ k : Fin (m + 1), MvPolynomial.eval (fun r ↦ z r.succ) (sys.den k) ≠ 0 } := by
      convert TauCeti.IsSemialgebraic.iInter
        (fun k : Fin (m + 1) ↦ TauCeti.isSemialgebraic_eval_ne_zero
          (MvPolynomial.rename Fin.succ (sys.den k))) using 1
      ext z
      simp [MvPolynomial.eval_rename, Function.comp_def]
    have h4 : TauCeti.IsSemialgebraic
        { z : Fin (m + 2) → ℝ |
          ∀ k : Fin (m + 1), MvPolynomial.eval (fun r ↦ z r.succ) (sys.num k) = 0 } := by
      convert TauCeti.IsSemialgebraic.iInter
        (fun k : Fin (m + 1) ↦ TauCeti.isSemialgebraic_eval_eq_zero
          (MvPolynomial.rename Fin.succ (sys.num k))) using 1
      ext z
      simp [MvPolynomial.eval_rename, Function.comp_def]
    have h5 : TauCeti.IsSemialgebraic
        { z : Fin (m + 2) → ℝ | ∀ b : Fin dOrth,
          ⟪(B b : EuclideanSpace ℝ (Fin (m + 1))),
            (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (fun r ↦ z r.succ) -
              (x₀ + z 0 • eUnit i)⟫_ℝ = 0 } := by
      convert TauCeti.IsSemialgebraic.iInter
        (fun b : Fin dOrth ↦ TauCeti.isSemialgebraic_eval_eq_zero (orthPoly b)) using 1
      ext z
      simp [horthPoly_eval]
    convert (((h1.inter h2).inter h3).inter h4).inter h5 using 1
    ext z
    simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  have hG_iff : ∀ z : Fin (m + 2) → ℝ, z ∈ G ↔
      lam₀ < z 0 ∧
        (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (fun r ↦ z r.succ) =
          sys.doseResponseVec i x₀ (z 0) := by
    intro z
    let x : EuclideanSpace ℝ (Fin (m + 1)) :=
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (fun r ↦ z r.succ)
    have hx_eq_iff :
        ((∀ k : Fin (m + 1), 0 < z k.succ) ∧
          (∀ k : Fin (m + 1), MvPolynomial.eval (fun r ↦ z r.succ) (sys.den k) ≠ 0) ∧
          (∀ k : Fin (m + 1), MvPolynomial.eval (fun r ↦ z r.succ) (sys.num k) = 0)) ↔
          sys.IsPositiveEquilibrium x := by
      rw [sys.isPositiveEquilibrium_iff]
      rfl
    have horth_iff :
        (∀ b : Fin dOrth,
          ⟪(B b : EuclideanSpace ℝ (Fin (m + 1))), x - (x₀ + z 0 • eUnit i)⟫_ℝ = 0) ↔
          x ∈ sys.stoichiometricCompatibilityClass (x₀ + z 0 • eUnit i) := by
      have horth_orth :
          x - (x₀ + z 0 • eUnit i) ∈ sys.stoichSubspaceᗮᗮ ↔
            x - (x₀ + z 0 • eUnit i) ∈ sys.stoichSubspace := by
        rw [Submodule.orthogonal_orthogonal]
      rw [sys.mem_stoichiometricCompatibilityClass_iff, ← horth_orth, Submodule.mem_orthogonal]
      refine ⟨fun hb w hw ↦ ?_, fun hw b ↦ hw (B b) (B b).2⟩
      have hrepr : w = ∑ b : Fin dOrth,
          B.repr ⟨w, hw⟩ b • (B b : EuclideanSpace ℝ (Fin (m + 1))) := by
        have h := congrArg Subtype.val (B.sum_repr ⟨w, hw⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        exact h.symm
      rw [hrepr, sum_inner]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [inner_smul_left, conj_trivial, hb b, mul_zero]
    have hz_mem_iff : z ∈ G ↔
        lam₀ < z 0 ∧ sys.IsPositiveEquilibrium x ∧
          x ∈ sys.stoichiometricCompatibilityClass (x₀ + z 0 • eUnit i) := by
      simp only [G, Set.mem_ofPred_eq, ← hx_eq_iff, ← horth_iff]
      tauto
    rw [hz_mem_iff]
    constructor
    · rintro ⟨hz0, hx_eq, hx_mem⟩
      exact ⟨hz0, (sys.doseResponseVec_eq_of_isPositiveEquilibrium
        (hlam₀ (z 0) hz0) hx_eq hx_mem).symm⟩
    · rintro ⟨hz0, hx_eq⟩
      obtain ⟨hpos, hmem⟩ := sys.doseResponseVec_spec_of_exists (hlam₀ (z 0) hz0).exists
      rw [← hx_eq] at hpos hmem
      exact ⟨hz0, hpos, hmem⟩
  let eInv : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
    (finSumFinEquiv (m := 2) (n := m)).trans
      ((finCongr (Nat.add_comm 2 m)).trans (Equiv.swap (1 : Fin (m + 2)) j.succ))
  let e : Fin (m + 2) ≃ Fin 2 ⊕ Fin m := eInv.symm
  have h0_ne_one : (0 : Fin (m + 2)) ≠ 1 :=
    Fin.ext_iff.not.mpr (by simp [Nat.mod_eq_of_lt])
  have heInv0 : eInv (Sum.inl 0) = 0 := by
    simp only [eInv, Equiv.trans_apply, finSumFinEquiv_apply_left]
    have hcast : finCongr (Nat.add_comm 2 m) (Fin.castAdd m (0 : Fin 2)) =
        (0 : Fin (m + 2)) := Fin.ext rfl
    rw [hcast, Equiv.swap_apply_of_ne_of_ne h0_ne_one (Fin.succ_ne_zero j).symm]
  have heInv1 : eInv (Sum.inl 1) = j.succ := by
    simp only [eInv, Equiv.trans_apply, finSumFinEquiv_apply_left]
    have hcast : finCongr (Nat.add_comm 2 m) (Fin.castAdd m (1 : Fin 2)) =
        (1 : Fin (m + 2)) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt])
    rw [hcast, Equiv.swap_apply_left]
  have he0 : e 0 = Sum.inl 0 := eInv.symm_apply_eq.mpr heInv0.symm
  have he1 : e j.succ = Sum.inl 1 := eInv.symm_apply_eq.mpr heInv1.symm
  let GSum : Set (Fin 2 ⊕ Fin m → ℝ) := (fun y : Fin 2 ⊕ Fin m → ℝ ↦ y ∘ e) ⁻¹' G
  have hGSum_semi : TauCeti.IsSemialgebraic GSum :=
    (TauCeti.isSemialgebraic_preimage_comp_equiv e).mpr hG_semi
  let G₂ : Set (Fin 2 → ℝ) :=
    { v | lam₀ < v 0 ∧ v 1 = sys.doseResponseCurve i j x₀ (v 0) }
  have hG₂_eq : (fun y : Fin 2 ⊕ Fin m → ℝ ↦ y ∘ Sum.inl) '' GSum = G₂ := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage, GSum, hG_iff, G₂, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hy0, hyvec⟩, rfl⟩
      have hy0' : (y ∘ e) 0 = y (Sum.inl 0) := congrArg y he0
      have hyj : ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (fun r ↦ (y ∘ e) r.succ)) j = (sys.doseResponseVec i x₀ ((y ∘ e) 0)) j :=
        congrArg (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u j) hyvec
      have hy1 : (y ∘ e) j.succ = y (Sum.inl 1) := congrArg y he1
      have hcoord_j : ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (fun r ↦ (y ∘ e) r.succ)) j = (y ∘ e) j.succ := rfl
      rw [hy0', hcoord_j, hy1, ← sys.doseResponseCurve_def] at hyj
      rw [hy0'] at hy0
      exact ⟨hy0, hyj⟩
    · rintro ⟨hv0, hv1⟩
      let z : Fin (m + 2) → ℝ := Fin.cons (v 0) (fun r ↦ sys.doseResponseVec i x₀ (v 0) r)
      have hz0 : z 0 = v 0 := rfl
      have hz_vec : (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (fun r ↦ z r.succ) =
          sys.doseResponseVec i x₀ (z 0) := by
        ext r
        rfl
      have hze : (z ∘ eInv) ∘ e = z := by
        ext a
        exact congrArg z (eInv.apply_symm_apply a)
      refine ⟨z ∘ eInv, ?_, ?_⟩
      · rw [hze]
        exact ⟨hz0 ▸ hv0, hz_vec⟩
      · ext a
        fin_cases a
        · exact congrArg z heInv0
        · exact (congrArg z heInv1).trans hv1.symm
  have hG₂_semi : TauCeti.IsSemialgebraic G₂ := by
    rw [← hG₂_eq]
    exact hGSum_semi.image_comp_inl
  let ψ : Fin 2 → Fin 1 ⊕ Fin 1 := fun a ↦ if a = 0 then Sum.inl 0 else Sum.inr 0
  have hgraph_semi : TauCeti.IsSemialgebraic
      (Equiv.sumArrowEquivProdArrow (Fin 1) (Fin 1) ℝ ⁻¹'
        { x : Fin 1 → ℝ | x 0 ∈ Set.Ioi lam₀ }.graphOn
          (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ sys.doseResponseCurve i j x₀ (x 0))) := by
    convert hG₂_semi.preimage_comp ψ using 1
    ext w
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, Function.comp_apply,
      funext_iff, Fin.forall_fin_one, ψ, G₂]
    simp [eq_comm]
  have hf_semi : TauCeti.IsSemialgebraicOn
      (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ sys.doseResponseCurve i j x₀ (x 0))
      { x : Fin 1 → ℝ | x 0 ∈ Set.Ioi lam₀ } :=
    TauCeti.isSemialgebraicOn_iff_graph.mpr hgraph_semi
  have hfin := hf_semi.finite_not_continuousWithinAt_unary
  let F : Finset ℝ := hfin.toFinset
  let lam₁ : ℝ := if h : F.Nonempty then max lam₀ (F.max' h) else lam₀
  have hlam₀_le : lam₀ ≤ lam₁ := by
    by_cases h : F.Nonempty
    · simp [lam₁, h]
    · simp [lam₁, h]
  have hcont : ContinuousOn (sys.doseResponseCurve i j x₀) (Set.Ioi lam₁) := by
    intro t ht
    have ht₀ : t ∈ Set.Ioi lam₀ := lt_of_le_of_lt hlam₀_le ht
    have ht_cont : ContinuousWithinAt (sys.doseResponseCurve i j x₀) (Set.Ioi lam₀) t := by
      by_contra hnot
      have htF : t ∈ F := hfin.mem_toFinset.mpr ⟨ht₀, hnot⟩
      have hne : F.Nonempty := ⟨t, htF⟩
      have hlam_eq : lam₁ = max lam₀ (F.max' hne) := dite_eq_left hne
      have hle : t ≤ lam₁ := by
        rw [hlam_eq]
        exact le_max_of_le_right (F.le_max' t htF)
      exact (lt_of_lt_of_le ht hle).false
    exact ht_cont.mono (Set.Ioi_subset_Ioi hlam₀_le)
  let G₂' : Set (Fin 2 → ℝ) := G₂ ∩ { v : Fin 2 → ℝ | lam₁ < v 0 }
  have hG₂'_semi : TauCeti.IsSemialgebraic G₂' := by
    refine hG₂_semi.inter ?_
    simpa using TauCeti.isSemialgebraic_eval_lt
      (MvPolynomial.C lam₁ : MvPolynomial (Fin 2) ℝ) (MvPolynomial.X 0)
  have hint : interior G₂' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have hv_mem : v ∈ G₂' := interior_subset hv
    have hnhds : G₂' ∈ 𝓝 v := mem_interior_iff_mem_nhds.mp hv
    let g : ℝ → Fin 2 → ℝ := Function.update v 1
    have hg_cont : Continuous g := continuous_const.update 1 continuous_id
    have hnhds' : G₂' ∈ 𝓝 (g (v 1)) := by
      simpa [g] using hnhds
    have hg_nhds : g ⁻¹' G₂' ∈ 𝓝 (v 1) := hg_cont.continuousAt.preimage_mem_nhds hnhds'
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hg_nhds
    have hmem1 : v 1 + δ / 2 ∈ g ⁻¹' G₂' := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hv1 : v 1 = sys.doseResponseCurve i j x₀ (v 0) := hv_mem.1.2
    have hv2 : g (v 1 + δ / 2) 1 = sys.doseResponseCurve i j x₀ (g (v 1 + δ / 2) 0) :=
      hmem1.1.2
    have hg0 : g (v 1 + δ / 2) 0 = v 0 := Function.update_of_ne (by decide) _ v
    have hg1 : g (v 1 + δ / 2) 1 = v 1 + δ / 2 := Function.update_self 1 _ v
    rw [hg0, hg1, ← hv1] at hv2
    linarith
  obtain ⟨p, hp_ne, hp_zero⟩ := hG₂'_semi.exists_ne_zero_polynomial_of_interior_eq_empty hint
  refine ⟨lam₁, mvPolyFinTwoEquivPolyPoly p,
    mvPolyFinTwoEquivPolyPoly.map_ne_zero_iff.mpr hp_ne, hcont, fun lam hlam ↦ ?_⟩
  let v : Fin 2 → ℝ := ![lam, sys.doseResponseCurve i j x₀ lam]
  have hv_mem : v ∈ G₂' := ⟨⟨lt_of_le_of_lt hlam₀_le hlam, rfl⟩, hlam⟩
  have hval := hp_zero v hv_mem
  rw [← bivariateEval_mvPolyFinTwoEquivPolyPoly p v] at hval
  exact hval

/-! ### 2. Convergence of species in the support of a positive conservation law -/

/-- If `α` is a positive conservation law of `sys` with `i ∉ conservationSupport α` and
`j ∈ conservationSupport α`, and `sys` has well-defined dose-response curves for input `i` at
`x₀`, then `lam ↦ sys.doseResponseCurve i j x₀ lam` converges as `lam → ∞` to a finite
nonnegative real limit `L ≥ 0`. -/
theorem tendsto_nonneg_of_mem_conservationSupport {n : ℕ}
    (sys : RationalReactionSystem n) (α : EuclideanSpace ℝ (Fin n))
    (hα : sys.IsPositiveConservationLaw α) (i j : Fin n)
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hdose : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L) := by
  obtain ⟨lam₁, P, hP_ne, hcont, hpoly⟩ :=
    doseResponseCurve_continuousOn_and_poly_eq_zero sys i j x₀ hdose
  obtain ⟨lam₂, hpos⟩ := sys.doseResponseCurve_pos hdose j
  obtain ⟨lam₃, hle⟩ := sys.doseResponseCurve_le_of_mem_conservationSupport hα hi hj hdose
  have hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ sys.doseResponseCurve i j x₀ lam :=
    (Filter.eventually_gt_atTop lam₂).mono fun lam hlam ↦ le_of_lt (hpos lam hlam)
  have hbound : ∀ᶠ lam in Filter.atTop,
      sys.doseResponseCurve i j x₀ lam ≤ ⟪α, x₀⟫_ℝ / α j :=
    (Filter.eventually_gt_atTop lam₃).mono fun lam hlam ↦ hle lam hlam
  obtain ⟨L, hL_nonneg, _, hL_tendsto⟩ :=
    tendsto_real_of_eventually_nonneg_of_eventually_le hP_ne hcont hpoly hnonneg hbound
  exact ⟨L, hL_nonneg, hL_tendsto⟩

/-! ### 3. Ubiquity of asymptotic ACR -/

/-- Pointwise baseline version of asymptotic ACR ubiquity: let `sys` be a rational reaction system
with well-defined dose-response curves for input `i` at a positive baseline state `x₀ ∈ ℝ^n_{> 0}`.
If `α` is a positive conservation law with `i ∉ conservationSupport α`, then there exists at
least one species `j ∈ conservationSupport α` that admits asymptotic ACR with respect to `i` at
`x₀`. -/
theorem exists_admitsAACRAt_of_positiveConservationLaw {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hx₀ : ∀ k, 0 < x₀ k) (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin n)) (hα : sys.IsPositiveConservationLaw α)
    (hi : i ∉ conservationSupport α) :
    ∃ j ∈ conservationSupport α, sys.AdmitsAACRAt i j x₀ := by
  have hex : ∀ j : Fin n, ∃ L : ℝ, j ∈ conservationSupport α →
      0 ≤ L ∧ Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L) := by
    intro j
    by_cases hj : j ∈ conservationSupport α
    · obtain ⟨L, hL0, hLlim⟩ :=
        tendsto_nonneg_of_mem_conservationSupport sys α hα i j hi hj x₀ hdose
      exact ⟨L, fun _ ↦ ⟨hL0, hLlim⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose L hL using hex
  have hsum_lim : Filter.Tendsto
      (fun lam ↦ ∑ j ∈ conservationSupport α, α j * sys.doseResponseCurve i j x₀ lam)
      Filter.atTop (nhds (∑ j ∈ conservationSupport α, α j * L j)) :=
    tendsto_finsetSum (conservationSupport α) fun j hj ↦ (hL j hj).2.const_mul (α j)
  obtain ⟨lam₀, hlam₀⟩ := sys.sum_conservationSupport_doseResponseCurve_eq hα hi hdose
  have hsum_const : Filter.Tendsto
      (fun lam ↦ ∑ j ∈ conservationSupport α, α j * sys.doseResponseCurve i j x₀ lam)
      Filter.atTop (nhds ⟪α, x₀⟫_ℝ) :=
    tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦
      (hlam₀ lam hlam).symm)
  have hsum_eq : ∑ j ∈ conservationSupport α, α j * L j = ⟪α, x₀⟫_ℝ :=
    tendsto_nhds_unique hsum_lim hsum_const
  have hinner_pos : 0 < ⟪α, x₀⟫_ℝ := inner_pos_of_isPositiveConservationLaw hα hx₀
  have hex_pos : ∃ j ∈ conservationSupport α, 0 < L j := by
    by_contra hnot
    push Not at hnot
    have hsum_zero : ∑ j ∈ conservationSupport α, α j * L j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hLj_zero : L j = 0 := le_antisymm (hnot j hj) (hL j hj).1
      rw [hLj_zero, mul_zero]
    linarith
  obtain ⟨j, hj, hLj_pos⟩ := hex_pos
  exact ⟨j, hj, (sys.admitsAACRAt_iff i j x₀).mpr ⟨hdose, L j, hLj_pos, (hL j hj).2⟩⟩

/-- Global positive baseline version of asymptotic ACR ubiquity: let `sys` be a rational reaction
system with well-defined dose-response curves for input `i` across `ℝ^n_{> 0}`. If `α` is a
positive conservation law with `i ∉ conservationSupport α`, then for every positive baseline state
`x₀ ∈ ℝ^n_{> 0}` there exists `j ∈ conservationSupport α` admitting asymptotic ACR with respect
to `i` at `x₀`. -/
theorem forall_exists_admitsAACRAt_of_positiveConservationLaw {n : ℕ}
    (sys : RationalReactionSystem n) (i : Fin n)
    (hdose : sys.HasWellDefinedDoseResponse i)
    (α : EuclideanSpace ℝ (Fin n)) (hα : sys.IsPositiveConservationLaw α)
    (hi : i ∉ conservationSupport α) :
    ∀ x₀ : EuclideanSpace ℝ (Fin n), (∀ k, 0 < x₀ k) →
      ∃ j ∈ conservationSupport α, sys.AdmitsAACRAt i j x₀ :=
  fun x₀ hx₀ ↦ exists_admitsAACRAt_of_positiveConservationLaw
    sys i x₀ hx₀ (hdose x₀ hx₀) α hα hi

/-- Asymptotic ACR ubiquity for mass-action chemical reaction networks: for any mass-action network
`(G, κ)` and positive conservation law `α` with `i ∉ conservationSupport α`, at every positive
baseline state `x₀` where the dose-response curve for input `i` is well-defined, there exists
`j ∈ conservationSupport α` admitting asymptotic ACR with respect to `i` at `x₀`. -/
theorem ChemicalReactionNetwork.exists_admitsAACRAt_of_positiveConservationLaw {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (i : Fin d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (G.toRationalReactionSystem κ).HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin d))
    (hα : (G.toRationalReactionSystem κ).IsPositiveConservationLaw α)
    (hi : i ∉ conservationSupport α) :
    ∃ j ∈ conservationSupport α, (G.toRationalReactionSystem κ).AdmitsAACRAt i j x₀ :=
  Papers.arxiv_2505_21900.exists_admitsAACRAt_of_positiveConservationLaw
    (G.toRationalReactionSystem κ) i x₀ hx₀ hdose α hα hi

/-- Asymptotic ACR ubiquity for `ODE.MassActionNetwork`: for any mass-action network `M` with a
nonnegative nonzero stoichiometric first integral `α` whose support avoids input species `i`, if
`RationalReactionSystem.ofMassActionNetwork M` has well-defined dose-response curves at `x₀`,
then some species `j ∈ conservationSupport α` admits asymptotic ACR with respect to `i` at `x₀`.
-/
theorem exists_admitsAACRAt_of_massActionNetwork {n : ℕ} {κ ρ : Type*} [Fintype ρ]
    (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) (i : Fin n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (RationalReactionSystem.ofMassActionNetwork M).HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin n))
    (hα_int : M.IsStoichiometricFirstIntegral (fun k ↦ α k))
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα_ne : α ≠ 0) (hi : i ∉ conservationSupport α) :
    ∃ j ∈ conservationSupport α,
      (RationalReactionSystem.ofMassActionNetwork M).AdmitsAACRAt i j x₀ :=
  exists_admitsAACRAt_of_positiveConservationLaw
    (RationalReactionSystem.ofMassActionNetwork M) i x₀ hx₀ hdose α
    ⟨(RationalReactionSystem.isConservationLaw_ofMassActionNetwork_iff M α).mpr hα_int,
      hα_nonneg, hα_ne⟩ hi

/-! ### 4. Algebraic criterion for asymptotic ACR -/

private lemma doseResponseCurve_eventually_poly_setup {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (P : Polynomial (Polynomial ℝ))
    (hP_root : ∃ lam₀ : ℝ,
      ∀ lam > lam₀, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0) :
    ∃ lam₂ : ℝ,
      ContinuousOn (sys.doseResponseCurve i j x₀) (Set.Ioi lam₂) ∧
      (∀ lam > lam₂, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0) ∧
      (∀ᶠ lam in Filter.atTop, 0 ≤ sys.doseResponseCurve i j x₀ lam) := by
  obtain ⟨lam₁, _, _, hcont, _⟩ :=
    doseResponseCurve_continuousOn_and_poly_eq_zero sys i j x₀ hdose
  obtain ⟨lam₀, hlam₀⟩ := hP_root
  let lam₂ : ℝ := max lam₀ lam₁
  have hcont₂ : ContinuousOn (sys.doseResponseCurve i j x₀) (Set.Ioi lam₂) :=
    hcont.mono (Set.Ioi_subset_Ioi (le_max_right lam₀ lam₁))
  have hroot₂ : ∀ lam > lam₂, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0 :=
    fun lam hlam ↦ hlam₀ lam (lt_of_le_of_lt (le_max_left lam₀ lam₁) hlam)
  obtain ⟨lam₃, hpos⟩ := sys.doseResponseCurve_pos hdose j
  have hnonneg : ∀ᶠ lam in Filter.atTop, 0 ≤ sys.doseResponseCurve i j x₀ lam :=
    (Filter.eventually_gt_atTop lam₃).mono fun lam hlam ↦ le_of_lt (hpos lam hlam)
  exact ⟨lam₂, hcont₂, hroot₂, hnonneg⟩

/-- Leading-coefficient root criterion for asymptotic ACR: let `sys` be a rational reaction system
with well-defined dose-response curves for input `i` at `x₀`, and let `α` be a positive
conservation law with `i ∉ conservationSupport α` and `j ∈ conservationSupport α`. If
`P : Polynomial (Polynomial ℝ)` is a nonzero bivariate polynomial annihilating the dose-response
curve `(sys.doseResponseCurve i j x₀ lam, lam)` for all sufficiently large `lam` and `0` is not
a root of the leading coefficient `P.leadingCoeff` with respect to `lam`, then species `j` admits
asymptotic ACR with respect to `i` at `x₀`. -/
theorem admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin n)) (hα : sys.IsPositiveConservationLaw α)
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0)
    (hP_root : ∃ lam₀ : ℝ,
      ∀ lam > lam₀, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0)
    (hq0 : P.leadingCoeff.eval 0 ≠ 0) :
    sys.AdmitsAACRAt i j x₀ := by
  obtain ⟨lam₂, hcont₂, hroot₂, hnonneg⟩ :=
    doseResponseCurve_eventually_poly_setup sys i j x₀ hdose P hP_root
  rcases tendsto_atTop_or_pos_of_nonneg_of_eval_zero_ne_zero hP hcont₂ hroot₂ hnonneg hq0 with
    ⟨L, hL_pos, hL_lim⟩ | htop
  · exact (sys.admitsAACRAt_iff i j x₀).mpr ⟨hdose, L, hL_pos, hL_lim⟩
  · exfalso
    obtain ⟨lam₄, hle⟩ := sys.doseResponseCurve_le_of_mem_conservationSupport hα hi hj hdose
    obtain ⟨lam, hlam_gt, hlam_large⟩ :=
      ((Filter.eventually_gt_atTop lam₄).and
        (Filter.tendsto_atTop.1 htop (⟪α, x₀⟫_ℝ / α j + 1))).exists
    have h1 := hle lam hlam_gt
    linarith

/-- Multivariate polynomial form of `admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`, where
`P : MvPolynomial (Fin 2) ℝ` has variable `0` representing `lam` and variable `1` representing
`sys.doseResponseCurve i j x₀ lam`. -/
theorem admitsAACRAt_of_mvPoly_leadingCoeff_eval_zero_ne_zero {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin n)) (hα : sys.IsPositiveConservationLaw α)
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0)
    (hP_root : ∃ lam₀ : ℝ, ∀ lam > lam₀,
      MvPolynomial.eval ![lam, sys.doseResponseCurve i j x₀ lam] P = 0)
    (hq0 : (mvPolyFinTwoEquivPolyPoly P).leadingCoeff.eval 0 ≠ 0) :
    sys.AdmitsAACRAt i j x₀ := by
  refine admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero sys i j x₀ hdose α hα hi hj
    (mvPolyFinTwoEquivPolyPoly P) (mvPolyFinTwoEquivPolyPoly.map_ne_zero_iff.mpr hP) ?_ hq0
  obtain ⟨lam₀, hlam₀⟩ := hP_root
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have hev := bivariateEval_mvPolyFinTwoEquivPolyPoly P ![lam, sys.doseResponseCurve i j x₀ lam]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev
  rw [hev]
  exact hlam₀ lam hlam

/-- Mass-action chemical reaction network specialization of
`admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero`. -/
theorem ChemicalReactionNetwork.admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero {d : ℕ}
    (G : ChemicalReactionNetwork d) (κ : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (i j : Fin d)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hdose : (G.toRationalReactionSystem κ).HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin d))
    (hα : (G.toRationalReactionSystem κ).IsPositiveConservationLaw α)
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0)
    (hP_root : ∃ lam₀ : ℝ, ∀ lam > lam₀,
      bivariateEval P ((G.toRationalReactionSystem κ).doseResponseCurve i j x₀ lam) lam = 0)
    (hq0 : P.leadingCoeff.eval 0 ≠ 0) :
    (G.toRationalReactionSystem κ).AdmitsAACRAt i j x₀ :=
  Papers.arxiv_2505_21900.admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero
    (G.toRationalReactionSystem κ) i j x₀ hdose α hα hi hj P hP hP_root hq0

/-- Leading-coefficient root criterion for `RationalReactionSystem.ofMassActionNetwork M`. -/
theorem admitsAACRAt_of_massActionNetwork_leadingCoeff_eval_zero_ne_zero {n : ℕ} {κ ρ : Type*}
    [Fintype ρ] (M : ODE.MassActionNetwork (Fin n) κ ρ ℝ) (i j : Fin n)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : (RationalReactionSystem.ofMassActionNetwork M).HasWellDefinedDoseResponseAt i x₀)
    (α : EuclideanSpace ℝ (Fin n))
    (hα_int : M.IsStoichiometricFirstIntegral (fun k ↦ α k))
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα_ne : α ≠ 0)
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0)
    (hP_root : ∃ lam₀ : ℝ, ∀ lam > lam₀,
      bivariateEval P
        ((RationalReactionSystem.ofMassActionNetwork M).doseResponseCurve i j x₀ lam) lam = 0)
    (hq0 : P.leadingCoeff.eval 0 ≠ 0) :
    (RationalReactionSystem.ofMassActionNetwork M).AdmitsAACRAt i j x₀ :=
  admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero
    (RationalReactionSystem.ofMassActionNetwork M) i j x₀ hdose α
    ⟨(RationalReactionSystem.isConservationLaw_ofMassActionNetwork_iff M α).mpr hα_int,
      hα_nonneg, hα_ne⟩ hi hj P hP hP_root hq0

/-- Divergence criterion: if a nonzero bivariate polynomial `P` annihilates the dose-response
curve of species `j` with respect to input `i` at `x₀` for sufficiently large `lam`, and
`P.leadingCoeff` has no nonnegative real roots, then the dose-response curve diverges to `+∞`. -/
theorem doseResponseCurve_divergesAt_of_forall_nonneg_ne_zero {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0)
    (hP_root : ∃ lam₀ : ℝ,
      ∀ lam > lam₀, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0)
    (hq : ∀ r : ℝ, 0 ≤ r → P.leadingCoeff.eval r ≠ 0) :
    sys.DivergesAt i j x₀ := by
  obtain ⟨_, hcont₂, hroot₂, hnonneg⟩ :=
    doseResponseCurve_eventually_poly_setup sys i j x₀ hdose P hP_root
  exact (sys.divergesAt_iff i j x₀).mpr ⟨hdose,
    tendsto_atTop_of_nonneg_of_forall_nonneg_ne_zero hP hcont₂ hroot₂ hnonneg hq⟩

/-- Eventual constancy for `λ`-independent annihilating polynomials: if a nonzero bivariate
polynomial `P` of degree `0` in `λ` annihilates the dose-response curve of species `j` at `x₀`
for `lam > lam₀`, then `sys.doseResponseCurve i j x₀` equals a strictly positive constant `c > 0`
for all sufficiently large `lam`. -/
theorem doseResponseCurve_eventually_eq_pos_const_of_natDegree_eq_zero {n : ℕ}
    (sys : RationalReactionSystem n) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀)
    (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) (hdeg : P.natDegree = 0)
    (hP_root : ∃ lam₀ : ℝ,
      ∀ lam > lam₀, bivariateEval P (sys.doseResponseCurve i j x₀ lam) lam = 0) :
    ∃ (c : ℝ) (lam₂ : ℝ), 0 < c ∧ P.leadingCoeff.eval c = 0 ∧
      ∀ lam > lam₂, sys.doseResponseCurve i j x₀ lam = c := by
  obtain ⟨lam₂, hcont₂, hroot₂, _⟩ :=
    doseResponseCurve_eventually_poly_setup sys i j x₀ hdose P hP_root
  obtain ⟨c, hqc, hconst⟩ :=
    eventually_eq_const_of_natDegree_eq_zero hP hdeg hcont₂ hroot₂
  obtain ⟨lam₃, hpos⟩ := sys.doseResponseCurve_pos hdose j
  let lamStar : ℝ := max lam₂ lam₃ + 1
  have hc_pos : 0 < c := by
    rw [← hconst lamStar (lt_of_le_of_lt (le_max_left lam₂ lam₃) (lt_add_one _))]
    exact hpos lamStar (lt_of_le_of_lt (le_max_right lam₂ lam₃) (lt_add_one _))
  exact ⟨c, lam₂, hc_pos, hqc, hconst⟩

end Papers.arxiv_2505_21900

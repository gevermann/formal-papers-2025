module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15276.Monogamy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef

/-!
# Strengthened Monogamy and the QMC SDP Relaxation

This module formalizes Lemma 3 (`lem:strengthened_monogamy`, citing Gribling–Sinjorgo–Sotirov
2025, Lemma 3.10 for `d = 14 / 15` and Lee–Parekh 2024, Lemma 4 for `d = 4 / 5`) as
`StrengthenedMonogamyHypothesis d` together with an unconditional proof for `d = 1 / 2`, and
establishes the QMC SDP upper bound and matching-polytope inequalities (`eqn:sdpupperbound`,
`eq:s_matching_relation`) of §4.2 in `arXiv:2504.15276`.

## Main definitions

* `StrengthenedMonogamyHypothesis`: strengthened monogamy bound
  `λ_max(H_G^{QMC}) ≤ W_G + M_G / d` (Lemma 3 of `arXiv:2504.15276`).
* `sym2Entry`: symmetrized matrix entry `(S i j + S j i) / 2` on `Sym2 V`.
* `stateCorrelation`: the `V × V` Pauli correlation matrix
  `S_{ij} = (1 / 3) Re Tr((X_i X_j + Y_i Y_j + Z_i Z_j) ρ)` of an `n`-qubit density matrix `ρ`.
* `IsQMCSDPCorrelation`: feasible correlation matrices for the QMC SDP + matching-polytope
  relaxation (§4.2).
* `qmcSDPObjective`, `qmcSDPValue`: objective and optimal value of the QMC SDP relaxation.

## Main results

* `maxFractionalMatching_le_two_mul_maxIntegralMatching`: greedy bound `FM_G ≤ 2 M_G`.
* `strengthenedMonogamyHypothesis_half`: unconditional `StrengthenedMonogamyHypothesis (1 / 2)`.
* `strengthenedMonogamy_transfer`: transfer of `StrengthenedMonogamyHypothesis d` to arbitrary
  finite vertex types.
* `s_matching_relation_of_densityMatrix`: **Eq. (14) (`eq:s_matching_relation`)** from
  `StrengthenedMonogamyHypothesis d`.
* `exists_optimal_qmcSDP`: **Eq. (13) (`eqn:sdpupperbound`)** (`λ_max(H_G^{QMC}) ≤ qmcSDPValue`).
* `mem_integralMatchingPolytope_iff`: Hahn–Banach characterization of the integral matching
  polytope (`main.tex` line 383).
-/

public section

open Matrix Finset Complex
open scoped Kronecker ComplexOrder

namespace Papers.arxiv_2504_15276

section StrengthenedMonogamy

/-- **Strengthened Monogamy of Entanglement** (`lem:strengthened_monogamy`, `arXiv:2504.15276`
Lemma 3, citing Gribling–Sinjorgo–Sotirov 2025, Lemma 3.10 for `d = 14 / 15`, and Lee–Parekh
2024, Lemma 4 for `d = 4 / 5`): for every finite weighted graph `G(V, E, w)` with nonnegative
weights, `λ_max(H_G^{QMC}) ≤ W_G + M_G / d`.

Because Gribling–Sinjorgo–Sotirov (2025) is an unrefereed preprint relying on numerical
verification on graphs up to 13 vertices, we state this hypothesis explicitly as a `Prop`
parameter for `d = 14 / 15` and `d = 1` (and prove `StrengthenedMonogamyHypothesis (1 / 2)`
unconditionally below). -/
def StrengthenedMonogamyHypothesis (d : ℝ) : Prop :=
  0 < d ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℝ),
    (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
    maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
      totalWeight G w + maxIntegralMatching G w / d

/-- Non-`@[simp]` characterization of `StrengthenedMonogamyHypothesis`. -/
theorem strengthenedMonogamyHypothesis_iff (d : ℝ) :
    StrengthenedMonogamyHypothesis d ↔
      0 < d ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Sym2 (Fin n) → ℝ),
        (∀ e ∈ G.edgeFinset, 0 ≤ w e) →
        maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
          totalWeight G w + maxIntegralMatching G w / d :=
  Iff.rfl

/-- Greedy matching weight bound: for any nonnegative weights, `FM_G ≤ 2 * M_G`. -/
theorem maxFractionalMatching_le_two_mul_maxIntegralMatching
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    maxFractionalMatching G w ≤ 2 * maxIntegralMatching G w := by
  classical
  have hmain : ∀ (E : Finset (Sym2 V)), E ⊆ G.edgeFinset →
      ∀ m : Sym2 V → ℝ, IsFractionalMatching G m →
      ∃ M : Finset (Sym2 V), IsMatchingSet G M ∧ M ⊆ E ∧
        ∑ e ∈ E, w e * m e ≤ 2 * ∑ e ∈ M, w e := by
    intro E
    induction hn : E.card using Nat.strong_induction_on generalizing E with
    | ind k ih =>
      intro hEG m hm
      by_cases hE : E.Nonempty
      · obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image E w hE
        let E' := E.filter fun e => ∀ v, ¬(v ∈ e ∧ v ∈ e₀)
        have hsub : E' ⊆ E := Finset.filter_subset _ _
        have hnot : e₀ ∉ E' := by
          intro hmem
          have hex : ∃ v, v ∈ e₀ := by
            induction e₀ using Sym2.ind with
            | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
          obtain ⟨v, hv⟩ := hex
          exact (Finset.mem_filter.mp hmem).2 v ⟨hv, hv⟩
        have hlt : E'.card < k := by
          rw [← hn]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ he₀)⟩)
        obtain ⟨M', hM', hM'sub, hle'⟩ := ih E'.card hlt E' rfl (hsub.trans hEG) m hm
        have hM : IsMatchingSet G (insert e₀ M') := by
          refine ⟨Finset.insert_subset (hEG he₀) hM'.1, fun e₁ h₁ e₂ h₂ hne v => ?_⟩
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact absurd rfl hne
          · intro ⟨hv₁, hv₂⟩
            exact (Finset.mem_filter.mp (hM'sub h₂')).2 v ⟨hv₂, hv₁⟩
          · intro ⟨hv₁, hv₂⟩
            exact (Finset.mem_filter.mp (hM'sub h₁')).2 v ⟨hv₁, hv₂⟩
          · exact hM'.2 e₁ h₁' e₂ h₂' hne v
        have he₀_notM' : e₀ ∉ M' := fun h => hnot (hM'sub h)
        refine ⟨insert e₀ M', hM, Finset.insert_subset he₀ (hM'sub.trans hsub), ?_⟩
        rw [Finset.sum_insert he₀_notM']
        let Einc := E.filter fun e => ∃ v, v ∈ e ∧ v ∈ e₀
        have hpart : ∑ e ∈ E, w e * m e = ∑ e ∈ Einc, w e * m e + ∑ e ∈ E', w e * m e := by
          have h := Finset.sum_filter_add_sum_filter_not E (fun e => ∃ v, v ∈ e ∧ v ∈ e₀)
            (fun e => w e * m e)
          simpa only [Einc, E', not_exists] using h.symm
        have hinc_le : ∑ e ∈ Einc, w e * m e ≤ 2 * w e₀ := by
          have hnd := G.not_isDiag_of_mem_edgeFinset (hEG he₀)
          obtain ⟨u, v, huv_eq, _⟩ : ∃ u v, e₀ = s(u, v) ∧ u ≠ v := by
            induction e₀ using Sym2.ind with
            | _ a b => exact ⟨a, b, rfl, Sym2.mk_isDiag_iff.not.mp hnd⟩
          have h1 : ∑ e ∈ Einc, w e * m e ≤ w e₀ * ∑ e ∈ Einc, m e := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e he => ?_
            have heE : e ∈ E := (Finset.mem_filter.mp he).1
            exact mul_le_mul_of_nonneg_right (hmax e heE) (hm.1 e (hEG heE)).1
          have h2 : ∑ e ∈ Einc, m e ≤ 2 := by
            have hsub_uv : Einc ⊆ (G.neighborFinset u).image (fun x => s(u, x)) ∪
                (G.neighborFinset v).image (fun x => s(v, x)) := by
              intro e he
              obtain ⟨heE, z, hze, hze₀⟩ := Finset.mem_filter.mp he
              rw [huv_eq, Sym2.mem_iff] at hze₀
              obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hze
              have hadj : G.Adj z x := G.mem_edgeFinset.mp (hEG heE)
              rw [Finset.mem_union]
              rcases hze₀ with rfl | rfl
              · exact Or.inl (Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset z x).mpr hadj, rfl⟩)
              · exact Or.inr (Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset z x).mpr hadj, rfl⟩)
            have hm_nn : ∀ e, 0 ≤ m e := fun e => by
              by_cases hmem : e ∈ G.edgeFinset
              · exact (hm.1 e hmem).1
              · rw [hm.2.1 e hmem]
            have hle_un : ∑ e ∈ Einc, m e ≤
                ∑ e ∈ (G.neighborFinset u).image (fun x => s(u, x)), m e +
                ∑ e ∈ (G.neighborFinset v).image (fun x => s(v, x)), m e := by
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_uv fun e _ _ => hm_nn e
              have h2 := Finset.sum_union_inter
                (s₁ := (G.neighborFinset u).image (fun x => s(u, x)))
                (s₂ := (G.neighborFinset v).image (fun x => s(v, x))) (f := m)
              have h3 : 0 ≤ ∑ e ∈ (G.neighborFinset u).image (fun x => s(u, x)) ∩
                  (G.neighborFinset v).image (fun x => s(v, x)), m e :=
                Finset.sum_nonneg fun e _ => hm_nn e
              linarith
            have hdeg_img : ∀ z : V, ∑ e ∈ (G.neighborFinset z).image (fun x => s(z, x)), m e =
                ∑ x ∈ G.neighborFinset z, m s(z, x) := fun z => by
              refine Finset.sum_image fun x₁ hx₁ x₂ _ heq => ?_
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h.symm (G.ne_of_adj ((G.mem_neighborFinset z x₁).mp hx₁))
            rw [hdeg_img u, hdeg_img v] at hle_un
            linarith [hm.2.2 u, hm.2.2 v]
          calc ∑ e ∈ Einc, w e * m e ≤ w e₀ * ∑ e ∈ Einc, m e := h1
            _ ≤ w e₀ * 2 := mul_le_mul_of_nonneg_left h2 (hw e₀ (hEG he₀))
            _ = 2 * w e₀ := mul_comm _ _
        linarith
      · have hEe : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
        subst hEe
        exact ⟨∅, isMatchingSet_empty G, Subset.rfl, by simp⟩
  obtain ⟨m, hm, hmeq⟩ := exists_maxFractionalMatching G w
  obtain ⟨M, hM, _, hle⟩ := hmain G.edgeFinset Subset.rfl m hm
  rw [← hmeq, matchingWeight_eq_sum]
  linarith [sum_le_maxIntegralMatching w hM]

/-- **Unconditional non-vacuity of `StrengthenedMonogamyHypothesis`**: `d = 1 / 2` holds on all
finite weighted graphs unconditionally under standard Lean axioms. -/
theorem strengthenedMonogamyHypothesis_half : StrengthenedMonogamyHypothesis (1 / 2) := by
  refine ⟨by norm_num, fun n G _ w hw => ?_⟩
  have h1 := fractional_monogamy_qmc G hw
  have h2 := maxFractionalMatching_le_two_mul_maxIntegralMatching G hw
  have hdiv : maxIntegralMatching G w / (1 / 2 : ℝ) = 2 * maxIntegralMatching G w := by ring
  linarith

/-- Transfer `StrengthenedMonogamyHypothesis d` from `Fin n` to an arbitrary finite vertex type. -/
theorem strengthenedMonogamy_transfer {V : Type*} [Fintype V] [DecidableEq V] {d : ℝ}
    (hd : StrengthenedMonogamyHypothesis d) (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
      totalWeight G w + maxIntegralMatching G w / d := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let w' : Sym2 (Fin (Fintype.card V)) → ℝ := fun x => w (x.map e.symm)
  have hG'_edge : ∀ x : Sym2 (Fin (Fintype.card V)),
      x ∈ G'.edgeFinset ↔ x.map e.symm ∈ G.edgeFinset := by
    intro x
    induction x using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      change s(a, b) ∈ G'.edgeSet ↔ s(e.symm a, e.symm b) ∈ G.edgeSet
      simp only [SimpleGraph.mem_edgeSet, G', Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, u, v, huv, h1, h2⟩
        rw [← h1, ← h2]
        simpa using huv
      · intro h
        exact ⟨fun hab => G.ne_of_adj h (congrArg e.symm hab), e.symm a, e.symm b, h,
          e.apply_symm_apply a, e.apply_symm_apply b⟩
  have hw' : ∀ x ∈ G'.edgeFinset, 0 ≤ w' x := fun x hx => hw _ ((hG'_edge x).mp hx)
  have hbound := hd.2 (Fintype.card V) G' w' hw'
  have hW : totalWeight G' w' = totalWeight G w := by
    rw [totalWeight_eq_sum, totalWeight_eq_sum]
    refine Finset.sum_nbij' (fun x => x.map e.symm) (fun x => x.map e)
      (fun x hx => (hG'_edge x).mp hx)
      (fun x hx => (hG'_edge (x.map e)).mpr (by simpa [Sym2.map_map] using hx))
      (fun x _ => by simp [Sym2.map_map])
      (fun x _ => by simp [Sym2.map_map])
      (fun _ _ => rfl)
  have hM : maxIntegralMatching G' w' = maxIntegralMatching G w := by
    rw [maxIntegralMatching_eq_sSup, maxIntegralMatching_eq_sSup]
    congr 1; ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M', hM', rfl⟩
      refine ⟨M'.image (Sym2.map e.symm), ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (hG'_edge x).mp (hM'.1 hx)
      · intro y₁ hy₁ y₂ hy₂ hne v ⟨hv₁, hv₂⟩
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
        have hne' : x₁ ≠ x₂ := fun h => hne (by rw [h])
        have hv1' : e v ∈ x₁ := by
          obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv₁
          simpa using ha
        have hv2' : e v ∈ x₂ := by
          obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv₂
          simpa using ha
        exact hM'.2 x₁ hx₁ x₂ hx₂ hne' (e v) ⟨hv1', hv2'⟩
      · rw [Finset.sum_image]
        intro x₁ _ x₂ _ heq
        have := congrArg (Sym2.map e) heq
        simpa [Sym2.map_map] using this
    · rintro ⟨M, hM, rfl⟩
      refine ⟨M.image (Sym2.map e), ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (hG'_edge (x.map e)).mpr (by simpa [Sym2.map_map] using hM.1 hx)
      · intro y₁ hy₁ y₂ hy₂ hne v ⟨hv₁, hv₂⟩
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
        have hne' : x₁ ≠ x₂ := fun h => hne (by rw [h])
        have hv1' : e.symm v ∈ x₁ := by
          obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv₁
          simpa using ha
        have hv2' : e.symm v ∈ x₂ := by
          obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv₂
          simpa using ha
        exact hM.2 x₁ hx₁ x₂ hx₂ hne' (e.symm v) ⟨hv1', hv2'⟩
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun x _ => ?_
          simp [w', Sym2.map_map]
        · intro x₁ _ x₂ _ heq
          have := congrArg (Sym2.map e.symm) heq
          simpa [Sym2.map_map] using this
  let eqv : (V → Fin 2) ≃ (Fin (Fintype.card V) → Fin 2) := Equiv.arrowCongr e (Equiv.refl _)
  have hH_sub : qmcHamiltonian G w = (qmcHamiltonian G' w').submatrix eqv eqv := by
    ext σ τ
    simp only [qmcHamiltonian_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply]
    refine Finset.sum_nbij'
      (fun x => ⟨x.1.map e, (hG'_edge (x.1.map e)).mpr (by simp [Sym2.map_map])⟩)
      (fun x => ⟨x.1.map e.symm, (hG'_edge x.1).mp x.2⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ => Finset.mem_attach _ _)
      (fun x _ => Subtype.ext (by simp [Sym2.map_map]))
      (fun x _ => Subtype.ext (by simp [Sym2.map_map]))
      (fun x _ => ?_)
    have hw_eq : w x.1 = w' (x.1.map e) := by simp [w', Sym2.map_map]
    rw [hw_eq]
    congr 1
    rcases x with ⟨ex, hex⟩
    induction ex using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp hex)
      have huv' : e u ≠ e v := e.injective.ne huv
      change embedQMC s(u, v) (Sym2.mk_isDiag_iff.not.mpr huv) σ τ =
        embedQMC s(e u, e v) (Sym2.mk_isDiag_iff.not.mpr huv') (eqv σ) (eqv τ)
      simp only [embedQMC_mk huv, embedQMC_mk huv', embed2_entry, eqv,
        Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_apply_apply]
      have hcond : (∀ z, z ≠ u → z ≠ v → σ z = τ z) ↔
          (∀ z', z' ≠ e u → z' ≠ e v → σ (e.symm z') = τ (e.symm z')) := by
        constructor
        · intro h z' h1 h2
          exact h (e.symm z') (fun heq => h1 (by rw [← heq, e.apply_symm_apply]))
            (fun heq => h2 (by rw [← heq, e.apply_symm_apply]))
        · intro h z h1 h2
          simpa using h (e z) (e.injective.ne h1) (e.injective.ne h2)
      by_cases hc : ∀ z, z ≠ u → z ≠ v → σ z = τ z
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hcond.mpr h'))]
  have hlam : maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
      maxEigenvalue (qmcHamiltonian G' w') (qmcHamiltonian_isHermitian G' w') := by
    rw [maxEigenvalue_le_iff_posSemidef_sub, hH_sub]
    have h1 : (((maxEigenvalue (qmcHamiltonian G' w') (qmcHamiltonian_isHermitian G' w') : ℝ) : ℂ) •
        (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
        (qmcHamiltonian G' w').submatrix eqv eqv) =
        (((maxEigenvalue (qmcHamiltonian G' w') (qmcHamiltonian_isHermitian G' w') : ℝ) : ℂ) •
          (1 : Matrix (Fin (Fintype.card V) → Fin 2) _ ℂ) -
          qmcHamiltonian G' w').submatrix eqv eqv := by
      ext σ τ; simp [Matrix.one_apply, eqv.injective.eq_iff]
    rw [h1]
    exact (posSemidef_maxEigenvalue_smul_one_sub (qmcHamiltonian_isHermitian G' w')).submatrix eqv
  rw [hW, hM] at hbound
  linarith [hlam, hbound]

/-- **Eq. (14) (`eq:s_matching_relation`)** for any density matrix `ρ`, deduced directly from
`StrengthenedMonogamyHypothesis d` (`main.tex` line 385). -/
theorem s_matching_relation_of_densityMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd : StrengthenedMonogamyHypothesis d)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {u : Sym2 V → ℝ} (hu : ∀ e ∈ G.edgeFinset, 0 ≤ u e) :
    ∑ e ∈ G.edgeFinset.attach,
      u e.1 * d * max (((embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) * ρ).trace).re - 1) 0 ≤
      maxIntegralMatching G u := by
  classical
  let F : Finset (Sym2 V) := G.edgeFinset.filter fun e =>
    ∃ he : ¬e.IsDiag, 1 < ((embedQMC e he * ρ).trace).re
  let uF : Sym2 V → ℝ := fun e => if e ∈ F then u e else 0
  have huF : ∀ e ∈ G.edgeFinset, 0 ≤ uF e := fun e he => by
    unfold uF; split_ifs <;> [exact hu e he; exact le_rfl]
  have hmono := strengthenedMonogamy_transfer hd G huF
  have htr_le := re_trace_mul_le_maxEigenvalue (qmcHamiltonian_isHermitian G uF) hρ
  have htr_exp : ((qmcHamiltonian G uF * ρ).trace).re =
      ∑ e ∈ G.edgeFinset.attach,
        uF e.1 * ((embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) * ρ).trace).re := by
    rw [qmcHamiltonian_eq_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hdiff : ∑ e ∈ G.edgeFinset.attach,
      u e.1 * max (((embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) * ρ).trace).re - 1) 0 =
      ((qmcHamiltonian G uF * ρ).trace).re - totalWeight G uF := by
    rw [htr_exp, totalWeight_eq_sum, ← Finset.sum_attach G.edgeFinset, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnd := G.not_isDiag_of_mem_edgeFinset e.2
    by_cases hgt : 1 < ((embedQMC e.1 hnd * ρ).trace).re
    · have hmem : e.1 ∈ F := Finset.mem_filter.mpr ⟨e.2, hnd, hgt⟩
      simp only [uF, ite_eq_left hmem, max_eq_left (sub_nonneg.mpr hgt.le)]
      ring
    · have hnot : e.1 ∉ F := by
        intro hmem
        obtain ⟨_, _, h⟩ := Finset.mem_filter.mp hmem
        exact hgt h
      simp only [uF, ite_eq_right hnot, zero_mul, sub_self,
        max_eq_right (sub_nonpos.mpr (not_lt.mp hgt)), mul_zero]
  have hMuF : maxIntegralMatching G uF ≤ maxIntegralMatching G u := by
    obtain ⟨M, hM, hMeq⟩ := exists_maxIntegralMatching G uF
    rw [← hMeq]
    calc ∑ e ∈ M, uF e ≤ ∑ e ∈ M, u e := Finset.sum_le_sum fun e he => by
            unfold uF; split_ifs <;> [exact le_rfl; exact hu e (hM.1 he)]
      _ ≤ maxIntegralMatching G u := sum_le_maxIntegralMatching u hM
  have hle1 : ∑ e ∈ G.edgeFinset.attach,
      u e.1 * max (((embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) * ρ).trace).re - 1) 0 ≤
      maxIntegralMatching G u / d := by
    rw [hdiff]
    have hstep : ((qmcHamiltonian G uF * ρ).trace).re - totalWeight G uF ≤
        maxIntegralMatching G uF / d := by linarith [htr_le, hmono]
    exact hstep.trans (div_le_div_of_nonneg_right hMuF hd.1.le)
  have hmul := mul_le_mul_of_nonneg_left hle1 hd.1.le
  rw [mul_div_cancel₀ _ hd.1.ne', Finset.mul_sum] at hmul
  convert hmul using 1
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Symmetric entry `(S i j + S j i) / 2` lifted to `Sym2 V`. -/
@[expose] noncomputable def sym2Entry {V : Type*} (S : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => (S i j + S j i) / 2, fun i j => by ring⟩

@[simp] theorem sym2Entry_mk {V : Type*} (S : Matrix V V ℝ) (i j : V) :
    sym2Entry S s(i, j) = (S i j + S j i) / 2 := rfl

/-- On a symmetric matrix `S`, `sym2Entry S s(i, j) = S i j`. -/
theorem sym2Entry_eq_of_isSymm {V : Type*} {S : Matrix V V ℝ} (hS : S.IsSymm) (i j : V) :
    sym2Entry S s(i, j) = S i j := by
  have hji : S j i = S i j := congrFun₂ hS i j
  simp [sym2Entry_mk, hji]

/-- The `V × V` Pauli correlation matrix `S_{ij} = (1 / 3) Re Tr((X_i X_j + Y_i Y_j + Z_i Z_j) ρ)`
of an `n`-qubit density matrix `ρ` (§4.2, Eq. (12)). -/
noncomputable def stateCorrelation {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ) : Matrix V V ℝ :=
  fun i j =>
    (1 / 3 : ℝ) * (((embed1 i pauliX * embed1 j pauliX +
      embed1 i pauliY * embed1 j pauliY +
      embed1 i pauliZ * embed1 j pauliZ) * ρ).trace).re

/-- `stateCorrelation ρ` is positive semidefinite with diagonal `1` for any density matrix `ρ`. -/
theorem stateCorrelation_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (stateCorrelation ρ).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, stateCorrelation]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [(commute_embed1 hij pauliX pauliX).symm.eq,
        (commute_embed1 hij pauliY pauliY).symm.eq,
        (commute_embed1 hij pauliZ pauliZ).symm.eq]
  · have hP : ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.IsHermitian →
        0 ≤ ∑ i : V, ∑ j : V, x i * x j * (((embed1 i P * embed1 j P) * ρ).trace).re := by
      intro P hP
      let M : Matrix (V → Fin 2) (V → Fin 2) ℂ := ∑ i : V, (x i : ℂ) • embed1 i P
      have hM_herm : M.IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, embed1_conjTranspose,
            hP.eq]
      have hM2_psd : (M * M).PosSemidef := by
        simpa only [hM_herm.eq] using Matrix.posSemidef_conjTranspose_mul_self M
      have htr0 := hM2_psd.trace_mul_nonneg hρ.posSemidef
      have hre0 : 0 ≤ (((M * M) * ρ).trace).re := by
        simpa using (Complex.le_def.mp htr0).1
      have hMM : M * M = ∑ i : V, ∑ j : V,
          ((x i : ℂ) * (x j : ℂ)) • (embed1 i P * embed1 j P) := by
        change (∑ i : V, (x i : ℂ) • embed1 i P) * M = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((x i : ℂ) • embed1 i P) * (∑ j : V, (x j : ℂ) • embed1 j P) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hexp : (((M * M) * ρ).trace).re =
          ∑ i : V, ∑ j : V, x i * x j * (((embed1 i P * embed1 j P) * ρ).trace).re := by
        rw [hMM]
        simp only [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    have hsum_eq :
        (x.sum fun i xi => x.sum fun j xj => star xi * stateCorrelation ρ i j * xj) =
        (1 / 3 : ℝ) *
          ((∑ i : V, ∑ j : V,
              x i * x j * (((embed1 i pauliX * embed1 j pauliX) * ρ).trace).re) +
           (∑ i : V, ∑ j : V,
              x i * x j * (((embed1 i pauliY * embed1 j pauliY) * ρ).trace).re) +
           (∑ i : V, ∑ j : V,
              x i * x j * (((embed1 i pauliZ * embed1 j pauliZ) * ρ).trace).re)) := by
      have hxsum :
          (x.sum fun i xi => x.sum fun j xj => star xi * stateCorrelation ρ i j * xj) =
          ∑ i : V, ∑ j : V, x i * stateCorrelation ρ i j * x j := by
        rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
        simp only [star_trivial]
      rw [hxsum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [stateCorrelation, add_mul, Matrix.trace_add, Complex.add_re]
      ring
    rw [hsum_eq]
    have h1 := hP pauliX isHermitian_pauliX
    have h2 := hP pauliY isHermitian_pauliY
    have h3 := hP pauliZ isHermitian_pauliZ
    linarith

/-- Diagonal entries of `stateCorrelation ρ` equal `1`. -/
theorem stateCorrelation_diag {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) (i : V) :
    stateCorrelation ρ i i = 1 := by
  unfold stateCorrelation
  rw [← embed1_mul, pauliX_mul_self, ← embed1_mul, pauliY_mul_self, ← embed1_mul, pauliZ_mul_self,
    embed1_one, add_mul, add_mul, one_mul, Matrix.trace_add, Matrix.trace_add, hρ.trace_eq_one]
  norm_num

/-- Edge energy relation `g_{ij} = (1 - 3 s_{ij}) / 2` (`main.tex` line 369). -/
theorem re_trace_embedQMC_eq_stateCorrelation {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {i j : V} (hij : i ≠ j) :
    ((embedQMC s(i, j) (Sym2.mk_isDiag_iff.not.mpr hij) * ρ).trace).re =
      (1 - 3 * sym2Entry (stateCorrelation ρ) s(i, j)) / 2 := by
  rw [sym2Entry_eq_of_isSymm (stateCorrelation_posSemidef hρ).isHermitian.isSymm i j,
    embedQMC_mk hij, embed2_hQMC_eq hij]
  unfold stateCorrelation
  have h1 : (((2 : ℂ)⁻¹ • (1 - embed1 i pauliX * embed1 j pauliX -
      embed1 i pauliY * embed1 j pauliY - embed1 i pauliZ * embed1 j pauliZ)) * ρ).trace =
      (2 : ℂ)⁻¹ * (1 - ((embed1 i pauliX * embed1 j pauliX +
        embed1 i pauliY * embed1 j pauliY +
        embed1 i pauliZ * embed1 j pauliZ) * ρ).trace) := by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [sub_mul, add_mul, one_mul, Matrix.trace_sub, Matrix.trace_add, hρ.trace_eq_one]
    ring
  rw [h1]
  have hre : ((2 : ℂ)⁻¹ * (1 - ((embed1 i pauliX * embed1 j pauliX +
      embed1 i pauliY * embed1 j pauliY +
      embed1 i pauliZ * embed1 j pauliZ) * ρ).trace)).re =
      (1 - (((embed1 i pauliX * embed1 j pauliX +
        embed1 i pauliY * embed1 j pauliY +
        embed1 i pauliZ * embed1 j pauliZ) * ρ).trace).re) / 2 := by
    rw [Complex.mul_re]
    norm_num
    ring
  rw [hre]
  ring

/-- Feasibility predicate for the QMC SDP + matching-polytope relaxation at parameter `d` (§4.2). -/
def IsQMCSDPCorrelation {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ) (S : Matrix V V ℝ) : Prop :=
  S.PosSemidef ∧
  (∀ v : V, S v v = 1) ∧
  (∀ u : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ u e) →
    ∑ e ∈ G.edgeFinset, u e * d * max (-(1 + 3 * sym2Entry S e) / 2) 0 ≤
      maxIntegralMatching G u)

/-- A feasible QMC SDP correlation matrix is positive semidefinite. -/
theorem IsQMCSDPCorrelation.posSemidef {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℝ} {S : Matrix V V ℝ}
    (hS : IsQMCSDPCorrelation G d S) : S.PosSemidef := hS.1

/-- A feasible QMC SDP correlation matrix has unit diagonal. -/
theorem IsQMCSDPCorrelation.diag {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℝ} {S : Matrix V V ℝ}
    (hS : IsQMCSDPCorrelation G d S) (v : V) : S v v = 1 := hS.2.1 v

/-- Matching-polytope constraint (`eq:s_matching_relation`) of a feasible QMC SDP matrix. -/
theorem IsQMCSDPCorrelation.matching_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℝ} {S : Matrix V V ℝ}
    (hS : IsQMCSDPCorrelation G d S) (u : Sym2 V → ℝ) (hu : ∀ e ∈ G.edgeFinset, 0 ≤ u e) :
    ∑ e ∈ G.edgeFinset, u e * d * max (-(1 + 3 * sym2Entry S e) / 2) 0 ≤
      maxIntegralMatching G u := hS.2.2 u hu

/-- Every true `n`-qubit density matrix induces a feasible QMC SDP correlation matrix under
`StrengthenedMonogamyHypothesis d`. -/
theorem isQMCSDPCorrelation_stateCorrelation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℝ}
    (hd : StrengthenedMonogamyHypothesis d)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    IsQMCSDPCorrelation G d (stateCorrelation ρ) := by
  refine ⟨stateCorrelation_posSemidef hρ, stateCorrelation_diag hρ, fun u hu => ?_⟩
  have h := s_matching_relation_of_densityMatrix G hd hρ hu
  rw [← Finset.sum_attach G.edgeFinset]
  refine le_trans ?_ h
  refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
  rcases e with ⟨ex, hex⟩
  induction ex using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp hex)
    have htr := re_trace_embedQMC_eq_stateCorrelation hρ hij
    have heq : ((embedQMC s(i, j) (G.not_isDiag_of_mem_edgeFinset hex) * ρ).trace).re - 1 =
        -(1 + 3 * sym2Entry (stateCorrelation ρ) s(i, j)) / 2 := by
      rw [htr]; ring
    rw [heq]

/-- Objective value `∑_{e ∈ E(G)} w_e (1 - 3 s_e) / 2` of the QMC SDP relaxation (§4.2). -/
@[expose] noncomputable def qmcSDPObjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (S : Matrix V V ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * ((1 - 3 * sym2Entry S e) / 2)

/-- Edge-sum representation of `qmcSDPObjective`. -/
theorem qmcSDPObjective_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (S : Matrix V V ℝ) :
    qmcSDPObjective G w S = ∑ e ∈ G.edgeFinset, w e * ((1 - 3 * sym2Entry S e) / 2) := rfl

/-- Optimal value of the QMC SDP + matching-polytope relaxation (§4.2, `eqn:sdpupperbound`). -/
noncomputable def qmcSDPValue {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (d : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ S, IsQMCSDPCorrelation G d S ∧ qmcSDPObjective G w S = c}

/-- For any density matrix `ρ`, `qmcSDPObjective G w (stateCorrelation ρ) = Re Tr(H_G^{QMC} ρ)`. -/
theorem qmcSDPObjective_stateCorrelation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {ρ : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    qmcSDPObjective G w (stateCorrelation ρ) = ((qmcHamiltonian G w * ρ).trace).re := by
  rw [qmcSDPObjective_eq_sum, qmcHamiltonian_eq_sum, Finset.sum_mul, Matrix.trace_sum,
    Complex.re_sum, ← Finset.sum_attach G.edgeFinset]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rcases e with ⟨ex, hex⟩
  induction ex using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp hex)
    exact (re_trace_embedQMC_eq_stateCorrelation hρ hij).symm

/-- Every feasible PSD correlation matrix has entries in `[-1, 1]`. -/
theorem abs_entry_le_one_of_posSemidef_diag_one {V : Type*} [Finite V]
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (hdiag : ∀ v, S v v = 1) (i j : V) :
    |S i j| ≤ 1 := by
  have := Fintype.ofFinite V
  classical
  have hsym : S j i = S i j := congrFun₂ hS.isHermitian.isSymm i j
  have hdot := Matrix.PosSemidef.dotProduct_mulVec_nonneg hS
  have hpos := hdot (Pi.single i (1 : ℝ) + Pi.single j 1)
  have hneg := hdot (Pi.single i (1 : ℝ) - Pi.single j 1)
  have heval : ∀ (a b : ℝ),
      star (a • Pi.single i (1 : ℝ) + b • Pi.single j 1) ⬝ᵥ
        (S *ᵥ (a • Pi.single i 1 + b • Pi.single j 1)) =
      a ^ 2 + b ^ 2 + 2 * a * b * S i j := fun a b => by
    simp only [star_trivial, dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      hdiag, hsym]
    ring
  have h1 : 0 ≤ 1 ^ 2 + 1 ^ 2 + 2 * 1 * 1 * S i j := by
    have h := heval 1 1; simp only [one_smul] at h; linarith
  have h2 : 0 ≤ 1 ^ 2 + (-1) ^ 2 + 2 * 1 * (-1) * S i j := by
    have h := heval 1 (-1)
    have heq : (1 : ℝ) • Pi.single i (1 : ℝ) + (-1 : ℝ) • Pi.single j 1 =
        Pi.single i 1 - Pi.single j 1 := by ext k; simp [sub_eq_add_neg]
    rw [heq] at h; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Eq. (13) (`eqn:sdpupperbound`)**: under `StrengthenedMonogamyHypothesis d`, there exists an
optimal SDP correlation matrix `S` with `λ_max(H_G^{QMC}) ≤ qmcSDPObjective G w S`. -/
theorem exists_optimal_qmcSDP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) {d : ℝ}
    (hd : StrengthenedMonogamyHypothesis d) :
    ∃ S : Matrix V V ℝ, IsQMCSDPCorrelation G d S ∧
      maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
        qmcSDPObjective G w S := by
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_trace_eq_maxEigenvalue (qmcHamiltonian_isHermitian G w)
  have hρ : Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ψ) :=
    Cslib.Quantum.isDensityMatrix_pureState hψ
  refine ⟨stateCorrelation (Cslib.Quantum.pureState ψ),
    isQMCSDPCorrelation_stateCorrelation G hd hρ, ?_⟩
  rw [qmcSDPObjective_stateCorrelation G w hρ, hmax]

/-- **Eq. (13) (`eqn:sdpupperbound`)**: `λ_max(H_G^{QMC}) ≤ qmcSDPValue G w d`. -/
theorem maxEigenvalue_qmc_le_qmcSDPValue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) {d : ℝ}
    (hd : StrengthenedMonogamyHypothesis d) :
    maxEigenvalue (qmcHamiltonian G w) (qmcHamiltonian_isHermitian G w) ≤
      qmcSDPValue G w d := by
  obtain ⟨S, hS, hle⟩ := exists_optimal_qmcSDP G w hd
  refine hle.trans (le_csSup ?_ ⟨S, hS, rfl⟩)
  refine ⟨∑ e ∈ G.edgeFinset, |w e| * 2, ?_⟩
  rintro _ ⟨S', hS', rfl⟩
  unfold qmcSDPObjective
  refine Finset.sum_le_sum fun e _ => ?_
  have habs : |sym2Entry S' e| ≤ 1 := by
    induction e using Sym2.ind with
    | _ i j =>
      have hi := abs_entry_le_one_of_posSemidef_diag_one hS'.1 hS'.2.1 i j
      have hj := abs_entry_le_one_of_posSemidef_diag_one hS'.1 hS'.2.1 j i
      rw [sym2Entry_mk, abs_le]
      rw [abs_le] at hi hj
      constructor <;> linarith
  have hfac : |(1 - 3 * sym2Entry S' e) / 2| ≤ 2 := by
    rw [abs_le] at habs ⊢
    constructor <;> linarith
  have h1 : w e * ((1 - 3 * sym2Entry S' e) / 2) ≤ |w e * ((1 - 3 * sym2Entry S' e) / 2)| :=
    le_abs_self _
  rw [abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hfac (abs_nonneg _))

/-- **Hahn–Banach characterization of the integral matching polytope** (`main.tex` line 383):
a nonnegative vector `x : Sym2 V → ℝ` supported on `G.edgeFinset` lies in the convex hull of
integral matchings iff `∑_{e ∈ E(G)} u_e x_e ≤ M_{(G, u)}` for every nonnegative reweighting `u`. -/
theorem mem_integralMatchingPolytope_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : Sym2 V → ℝ}
    (hx0 : ∀ e ∈ G.edgeFinset, 0 ≤ x e) (hxoff : ∀ e ∉ G.edgeFinset, x e = 0) :
    x ∈ convexHull ℝ {m : Sym2 V → ℝ | ∃ M, IsMatchingSet G M ∧ m = matchingIndicator M} ↔
      ∀ u : Sym2 V → ℝ, (∀ e ∈ G.edgeFinset, 0 ≤ u e) →
        ∑ e ∈ G.edgeFinset, u e * x e ≤ maxIntegralMatching G u := by
  classical
  let P : Set (Sym2 V → ℝ) :=
    convexHull ℝ {m : Sym2 V → ℝ | ∃ M, IsMatchingSet G M ∧ m = matchingIndicator M}
  constructor
  · intro hx u hu
    let f : (Sym2 V → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun m => ∑ e ∈ G.edgeFinset, u e * m e
        map_add' := fun m₁ m₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c m => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring }
    have hsub : {m : Sym2 V → ℝ | ∃ M, IsMatchingSet G M ∧ m = matchingIndicator M} ⊆
        {m | f m ≤ maxIntegralMatching G u} := by
      rintro m ⟨M, hM, rfl⟩
      change matchingWeight G u (matchingIndicator M) ≤ maxIntegralMatching G u
      rw [matchingWeight_matchingIndicator u hM]
      exact sum_le_maxIntegralMatching u hM
    have hconv : Convex ℝ {m : Sym2 V → ℝ | f m ≤ maxIntegralMatching G u} := by
      intro m₁ hm₁ m₂ hm₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hm₁ hm₂ ⊢
      calc a * f m₁ + b * f m₂
          ≤ a * maxIntegralMatching G u + b * maxIntegralMatching G u :=
            add_le_add (mul_le_mul_of_nonneg_left hm₁ ha) (mul_le_mul_of_nonneg_left hm₂ hb)
        _ = (a + b) * maxIntegralMatching G u := by ring
        _ = maxIntegralMatching G u := by rw [hab, one_mul]
    exact convexHull_min hsub hconv hx
  · intro hbound
    by_contra hxnot
    have hfin : {m : Sym2 V → ℝ | ∃ M, IsMatchingSet G M ∧ m = matchingIndicator M}.Finite :=
      ((G.edgeFinset.powerset.image matchingIndicator).finite_toSet).subset (by
        rintro m ⟨M, hM, rfl⟩
        exact Finset.mem_image.mpr ⟨M, Finset.mem_powerset.mpr hM.1, rfl⟩)
    have hP_comp : IsCompact P := hfin.isCompact_convexHull (𝕜 := ℝ)
    have hP_closed : IsClosed P := hP_comp.isClosed
    have hP_conv : Convex ℝ P := convex_convexHull _ _
    obtain ⟨f, s, hfs, hfx⟩ := geometric_hahn_banach_closed_point hP_conv hP_closed hxnot
    let u : Sym2 V → ℝ := fun e => max (f (Pi.single e 1)) 0
    have hu : ∀ e ∈ G.edgeFinset, 0 ≤ u e := fun e _ => le_max_right _ _
    have hfx_eq : f x = ∑ e ∈ G.edgeFinset, f (Pi.single e 1) * x e := by
      have hx_sum : x = ∑ e ∈ G.edgeFinset, x e • Pi.single e (1 : ℝ) := by
        ext e
        rw [Finset.sum_apply]
        by_cases he : e ∈ G.edgeFinset
        · rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact absurd he h
        · rw [hxoff e he]
          symm
          refine Finset.sum_eq_zero fun e' he' => ?_
          have hne : e ≠ e' := fun h => he (h ▸ he')
          simp [Pi.single_eq_of_ne hne]
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hfx_le : f x ≤ ∑ e ∈ G.edgeFinset, u e * x e := by
      rw [hfx_eq]
      exact Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hx0 e he)
    have hM_le : maxIntegralMatching G u ≤ s := by
      obtain ⟨M, hM, hMeq⟩ := exists_maxIntegralMatching G u
      rw [← hMeq]
      let M' := M.filter fun e => 0 < f (Pi.single e 1)
      have hM' : IsMatchingSet G M' := hM.subset (Finset.filter_subset _ _)
      have hM'_in : matchingIndicator M' ∈ P :=
        subset_convexHull _ _ ⟨M', hM', rfl⟩
      have hfM' : f (matchingIndicator M') < s := hfs _ hM'_in
      have hval : ∑ e ∈ M, u e = f (matchingIndicator M') := by
        have hind : matchingIndicator M' = ∑ e ∈ M', Pi.single e (1 : ℝ) := by
          ext e
          rw [Finset.sum_apply, matchingIndicator_eq_ite]
          by_cases he : e ∈ M'
          · rw [ite_eq_left he, Finset.sum_eq_single e]
            · simp
            · intro e' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
            · intro h; exact absurd he h
          · rw [ite_eq_right he]
            symm
            refine Finset.sum_eq_zero fun e' he' => ?_
            have hne : e ≠ e' := fun h => he (h ▸ he')
            simp [Pi.single_eq_of_ne hne]
        rw [hind, map_sum]
        rw [← Finset.sum_filter_add_sum_filter_not M (fun e => 0 < f (Pi.single e 1)) u]
        have hpos_sum : ∑ e ∈ M', u e = ∑ e ∈ M', f (Pi.single e 1) :=
          Finset.sum_congr rfl fun e he =>
            max_eq_left (Finset.mem_filter.mp he).2.le
        have hneg_sum : ∑ e ∈ M.filter (fun e => ¬0 < f (Pi.single e 1)), u e = 0 :=
          Finset.sum_eq_zero fun e he =>
            max_eq_right (not_lt.mp (Finset.mem_filter.mp he).2)
        rw [hneg_sum, add_zero]
        exact hpos_sum
      linarith
    linarith [hbound u hu]

end StrengthenedMonogamy

end Papers.arxiv_2504_15276

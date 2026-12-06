module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151v1,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2510_16151.Defs
public import Papers.arxiv_2510_16151.EllipticQuadric
public import Papers.arxiv_2510_16151.HaemersRank
public import Papers.arxiv_2510_16151.LovaszTheta
public import Papers.arxiv_2510_16151.RatioBound

import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

/-!
# Concrete Graph Families and Capacity Examples (`C_5`, `Q_d^{d-1}`, and `Q^-(5, q)`)

Formalization of the concrete graph examples from Abiad–Dalfó–Fiol (`arXiv:2510.16151v1`):

1. **The `5`-cycle `C_5`**: Hoffman ratio bound `√5` and Shannon capacity `Θ(C_5) = √5`.
2. **Hypercube powers `Q_d^{d-1}` (Example 3.6 and Figure 2)**: explicit isomorphism with the
   cocktail party graph `CP(2^{d-1})`, strongly regular parameters, exact spectrum,
   `Θ(Q_d^{d-1}) = 2`, and the `Q_3^2` specialization (`SRG(8, 6; 4, 6)` with spectrum
   `{6^1, 0^4, (-2)^3}`).
3. **Elliptic quadric realizations at `q = 2, 3` and joint non-vacuity (§4)**: complement of the
   Schläfli graph (`SRG(27, 10; 1, 5)`, spectrum `{10^1, 1^{20}, (-5)^6}`, `1`-Shannon polynomial
   `(27)⁻¹ (1 - x)`, `Θ ≤ R ≤ 7 < 9 = ϑ`), first subconstituent of the McLaughlin graph
   (`SRG(112, 30; 2, 10)`, spectrum `{30^1, 2^{90}, (-10)^{21}}`, `1`-Shannon polynomial
   `(-224)⁻¹ (x - 2)`, `Θ ≤ R ≤ 22 < 28 = ϑ`), and joint non-vacuity over every finite field.
-/

public section

open scoped Finset Matrix Polynomial
open SimpleGraph (cycleGraph hypercubeGraph cocktailPartyGraph)

namespace Papers.arxiv_2510_16151

/-! ### 1. The `5`-Cycle `C_5` (§3.1) -/

section CycleFive

/-- Explicit `5`-element independent set `{(0,0), (1,2), (2,4), (3,1), (4,3)}` in
`(cycleGraph 5).strongPow 2`. -/
@[nolint defsWithUnderscore]
def cycleFiveSquareIndepSet : Finset (Fin 2 → Fin 5) :=
  {![0, 0], ![1, 2], ![2, 4], ![3, 1], ![4, 3]}

private lemma cycleFiveSquareIndepSet_card : cycleFiveSquareIndepSet.card = 5 := by
  decide

private lemma cycleFiveSquareIndepSet_nadj :
    ∀ u ∈ cycleFiveSquareIndepSet, ∀ v ∈ cycleFiveSquareIndepSet,
      u ≠ v → ¬ ((cycleGraph 5).strongPow 2).Adj u v := by
  decide

/-- **The `5`-cycle example (§3.1)**: `C_5` has extremal eigenvalues `2` and `-(1 + √5) / 2`,
Hoffman bound `H_1 = √5`, Lovász number `ϑ(C_5) = √5`, and Shannon capacity `Θ(C_5) = √5`. -/
theorem cycleGraph_five_shannonCapacity :
    (cycleGraph 5).adjEigenvalues ⟨0, by decide⟩ = 2 ∧
      (cycleGraph 5).adjEigenvalues ⟨4, by decide⟩ = -(1 + Real.sqrt 5) / 2 ∧
      hoffmanRatioBound 5 2 (-(1 + Real.sqrt 5) / 2) = Real.sqrt 5 ∧
      (cycleGraph 5).lovaszTheta = Real.sqrt 5 ∧
      (cycleGraph 5).shannonCapacity = Real.sqrt 5 := by
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 :=
    SimpleGraph.isRegularOfDegree_cycleGraph (by omega)
  have htop : (cycleGraph 5).adjEigenvalues ⟨0, by decide⟩ = 2 := by
    rw [← distinctEigenvalues_zero_eq_max, distinctEigenvalues_zero_eq_degree hreg]
    norm_num
  have hbot : (cycleGraph 5).adjEigenvalues ⟨4, by decide⟩ = -(1 + Real.sqrt 5) / 2 := by
    have hlast := adjEigenvalues_last_cycleGraph_odd (n := 5) (by omega) (by decide)
    have hidx : (⟨Fintype.card (Fin 5) - 1, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin 5))) = ⟨4, by decide⟩ := by decide
    rw [hidx] at hlast
    rw [hlast]
    norm_num [hc5]
    ring
  have hden : (2 : ℝ) - -(1 + Real.sqrt 5) / 2 ≠ 0 := by
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  have hhoff : hoffmanRatioBound 5 2 (-(1 + Real.sqrt 5) / 2) = Real.sqrt 5 := by
    rw [hoffmanRatioBound_def, div_eq_iff hden]
    linear_combination -1 / 2 * h5_sq
  have hlov : (cycleGraph 5).lovaszTheta = Real.sqrt 5 := by
    rw [lovaszTheta_cycleGraph_odd (n := 5) (by omega) (by decide)]
    norm_num [hc5]
    have h1 : (1 : ℝ) + (1 + Real.sqrt 5) / 4 ≠ 0 := by positivity
    rw [div_eq_iff h1]
    linear_combination -1 / 4 * h5_sq
  have hup : (cycleGraph 5).shannonCapacity ≤ Real.sqrt 5 :=
    (cycleGraph 5).shannonCapacity_le_lovaszTheta.trans_eq hlov
  have hind :
      ((cycleGraph 5).strongPow 2).IsIndepSet (cycleFiveSquareIndepSet : Set (Fin 2 → Fin 5)) :=
    fun u hu v hv hne ↦ cycleFiveSquareIndepSet_nadj u (Finset.mem_coe.mp hu)
      v (Finset.mem_coe.mp hv) hne
  have h5_le : 5 ≤ ((cycleGraph 5).strongPow 2).indepNum :=
    cycleFiveSquareIndepSet_card ▸ hind.card_le_indepNum
  have hlow : Real.sqrt 5 ≤ (cycleGraph 5).shannonCapacity := by
    have hr := (cycleGraph 5).indepNum_rpow_le_shannonCapacity (k := 2) (by decide)
    have h5R :
        (5 : ℝ) ^ (1 / (2 : ℝ)) ≤ (((cycleGraph 5).strongPow 2).indepNum : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h5_le) (by positivity)
    rw [Real.sqrt_eq_rpow]
    exact h5R.trans (by simpa using hr)
  exact ⟨htop, hbot, hhoff, hlov, le_antisymm hup hlow⟩

end CycleFive

/-! ### 2. Hypercube Powers `Q_d^{d-1}` (Example 3.6 and Figure 2) -/

section HypercubePower

private def hypercubeHalfEquiv (d : ℕ) (hd : 2 ≤ d) :
    (Fin d → Bool) ≃ (Fin (d - 1) → Bool) × Bool where
  toFun u := (fun i ↦ xor (u ⟨0, by omega⟩) (u ⟨i.val + 1, by omega⟩), u ⟨0, by omega⟩)
  invFun p j := if hj : j.val = 0 then p.2 else xor p.2 (p.1 ⟨j.val - 1, by omega⟩)
  left_inv u := by
    ext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      simp [hj0]
    · simp only [hj, ↓reduceDIte]
      have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      rw [hidx]
      cases u ⟨0, by omega⟩ <;> cases u j <;> rfl
  right_inv p := by
    ext j
    · simp only [show j.val + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      cases p.2 <;> cases p.1 j <;> rfl
    · simp

private lemma hammingDist_eq_card_iff_forall_ne {ι : Type*} [Fintype ι] (u v : ι → Bool) :
    hammingDist u v = Fintype.card ι ↔ ∀ j : ι, v j = !u j := by
  rw [hammingDist, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := (Finset.mem_filter.mp (h j)).2
    cases hu : u j <;> cases hv : v j <;> simp_all
  · simp [h j]

private lemma hypercubeHalfEquiv_fst_eq_iff {d : ℕ} (hd : 2 ≤ d) (u v : Fin d → Bool) :
    (hypercubeHalfEquiv d hd u).1 = (hypercubeHalfEquiv d hd v).1 ↔
      u = v ∨ ∀ j : Fin d, v j = !u j := by
  constructor
  · intro heq
    by_cases h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩
    · left; ext j
      by_cases hj : j.val = 0
      · exact (Fin.ext hj : j = ⟨0, by omega⟩) ▸ h0
      · have hi := congrFun heq ⟨j.val - 1, by omega⟩
        have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
        simp only [hypercubeHalfEquiv, Equiv.coe_fn_mk, hidx] at hi
        rw [h0] at hi
        cases hv0 : v ⟨0, by omega⟩ <;> cases hu : u j <;> cases hv : v j <;> simp_all
    · right
      have hnot0 : v ⟨0, by omega⟩ = !u ⟨0, by omega⟩ := by
        cases hu : u ⟨0, by omega⟩ <;> cases hv : v ⟨0, by omega⟩ <;> simp_all
      intro j
      by_cases hj : j.val = 0
      · exact (Fin.ext hj : j = ⟨0, by omega⟩) ▸ hnot0
      · have hi := congrFun heq ⟨j.val - 1, by omega⟩
        have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
        simp only [hypercubeHalfEquiv, Equiv.coe_fn_mk, hidx] at hi
        rw [hnot0] at hi
        cases ha : u ⟨0, by omega⟩ <;> cases hb : u j <;> cases hc : v j <;> simp_all
  · rintro (rfl | hnot)
    · rfl
    · ext i
      simp only [hypercubeHalfEquiv, Equiv.coe_fn_mk, hnot]
      cases u ⟨0, by omega⟩ <;> cases u ⟨i.val + 1, by omega⟩ <;> rfl

/-- Explicit graph isomorphism
`(hypercubeGraph d).graphPower (d - 1) ≃g cocktailPartyGraph (2 ^ (d - 1))` for `d ≥ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def hypercubePowerIsoCocktailParty (d : ℕ) (hd : 2 ≤ d) :
    (hypercubeGraph d).graphPower (d - 1) ≃g cocktailPartyGraph (2 ^ (d - 1)) where
  toEquiv := (hypercubeHalfEquiv d hd).trans
    (Equiv.prodCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl Bool))
  map_rel_iff' {u v} := by
    rw [SimpleGraph.cocktailPartyGraph_adj, SimpleGraph.graphPower_adj]
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst]
    rw [ne_eq, (Fintype.equivFinOfCardEq (α := Fin (d - 1) → Bool) (n := 2 ^ (d - 1))
        (by simp)).injective.eq_iff,
      hypercubeHalfEquiv_fst_eq_iff hd u v, not_or, ← hammingDist_eq_card_iff_forall_ne,
      Fintype.card_fin, SimpleGraph.edist_hypercubeGraph, Nat.cast_le]
    have hle : hammingDist u v ≤ d := by
      simpa using (hammingDist_le_card_fintype (x := u) (y := v))
    constructor
    · rintro ⟨hne, hnd⟩
      exact ⟨hne, by omega⟩
    · rintro ⟨hne, hle1⟩
      exact ⟨hne, by omega⟩

private lemma cocktailPartyGraph_isSRGWith {m : ℕ} (hm : 2 ≤ m) :
    (cocktailPartyGraph m).IsSRGWith (2 * m) (2 * (m - 1)) (2 * m - 4) (2 * (m - 1)) where
  card := by simp; ring
  regular := SimpleGraph.isRegularOfDegree_cocktailPartyGraph (by omega)
  of_adj u v hadj := by
    rw [SimpleGraph.cocktailPartyGraph_adj] at hadj
    have hcard : Fintype.card ((cocktailPartyGraph m).commonNeighbors u v) =
        ((Finset.univ.erase u.1).erase v.1).card * 2 := by
      rw [← Fintype.card_bool, ← Fintype.card_coe, ← Fintype.card_prod]
      refine Fintype.card_congr
        ⟨fun w ↦ (⟨w.1.1, by
            have hw := w.2
            rw [SimpleGraph.mem_commonNeighbors, SimpleGraph.cocktailPartyGraph_adj,
              SimpleGraph.cocktailPartyGraph_adj] at hw
            exact Finset.mem_erase.mpr
              ⟨hw.2.symm, Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩⟩⟩, w.1.2),
          fun p ↦ ⟨(p.1.1, p.2), by
            have hp := p.1.2
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
            rw [SimpleGraph.mem_commonNeighbors, SimpleGraph.cocktailPartyGraph_adj,
              SimpleGraph.cocktailPartyGraph_adj]
            exact ⟨hp.2.symm, hp.1.symm⟩⟩,
          fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hadj.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  of_not_adj u v _hn hnadj := by
    rw [SimpleGraph.cocktailPartyGraph_adj, not_not] at hnadj
    have hcard : Fintype.card ((cocktailPartyGraph m).commonNeighbors u v) =
        (Finset.univ.erase u.1).card * 2 := by
      rw [← Fintype.card_bool, ← Fintype.card_coe, ← Fintype.card_prod]
      refine Fintype.card_congr
        ⟨fun w ↦ (⟨w.1.1, by
            have hw := w.2
            rw [SimpleGraph.mem_commonNeighbors, SimpleGraph.cocktailPartyGraph_adj] at hw
            exact Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_univ _⟩⟩, w.1.2),
          fun p ↦ ⟨(p.1.1, p.2), by
            have hp := p.1.2
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
            rw [SimpleGraph.mem_commonNeighbors, SimpleGraph.cocktailPartyGraph_adj,
              SimpleGraph.cocktailPartyGraph_adj, ← hnadj]
            exact ⟨hp.symm, hp.symm⟩⟩,
          fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

private def commonNeighborsEquiv_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : G.commonNeighbors u v ≃ H.commonNeighbors (e u) (e v) where
  toFun w := ⟨e w.1, by
    have hw := w.2
    rw [SimpleGraph.mem_commonNeighbors] at hw
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨e.map_rel_iff.mpr hw.1, e.map_rel_iff.mpr hw.2⟩⟩
  invFun w := ⟨e.symm w.1, by
    have hw := w.2
    rw [SimpleGraph.mem_commonNeighbors] at hw
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨by simpa using e.symm.map_rel_iff.mpr hw.1,
      by simpa using e.symm.map_rel_iff.mpr hw.2⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

private lemma isSRGWith_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {n k ℓ μ : ℕ} (hH : H.IsSRGWith n k ℓ μ) : G.IsSRGWith n k ℓ μ := by
  classical
  refine ⟨(Fintype.card_congr e.toEquiv).trans hH.card, fun u ↦ ?_, fun u v hadj ↦ ?_,
    fun u v hne hnadj ↦ ?_⟩
  · have hcard : (G.neighborFinset u).card = (H.neighborFinset (e u)).card :=
      Finset.card_bij (fun w _ ↦ e w)
        (fun w hw ↦ (H.mem_neighborFinset _ _).mpr
          (e.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hw)))
        (fun _ _ _ _ h ↦ e.injective h)
        (fun w hw ↦ ⟨e.symm w, (G.mem_neighborFinset _ _).mpr
          (by
            have hadj : H.Adj (e u) w := (H.mem_neighborFinset _ _).mp hw
            simpa using e.symm.map_rel_iff.mpr hadj), by simp⟩)
    rw [← G.card_neighborFinset_eq_degree, hcard, H.card_neighborFinset_eq_degree, hH.regular (e u)]
  · exact (Fintype.card_congr (commonNeighborsEquiv_of_iso e u v)).trans
      (hH.of_adj (e u) (e v) (e.map_rel_iff.mpr hadj))
  · exact (Fintype.card_congr (commonNeighborsEquiv_of_iso e u v)).trans
      (hH.of_not_adj (e.injective.ne hne) (fun h ↦ hnadj (e.map_rel_iff.mp h)))

/-- **Hypercube `(d - 1)`-power (Example 3.6)**: for `d ≥ 2`, `Q_d^{d-1}` is strongly regular with
parameters `(2^d, 2^d - 2; 2^d - 4, 2^d - 2)`, has eigenvalues `2^d - 2`, `0`, `-2` with
multiplicities `1`, `2^(d-1)`, `2^(d-1) - 1`, Hoffman bound `H_1 = 2`, and Shannon capacity
`Θ(Q_d^{d-1}) = 2`. -/
theorem hypercubeGraph_power_capacity_and_spectrum (d : ℕ) (hd : 2 ≤ d) :
    let H := (hypercubeGraph d).graphPower (d - 1)
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    H.IsSRGWith (2 ^ d) (2 ^ d - 2) (2 ^ d - 4) (2 ^ d - 2) ∧
      H.eigenvalueMultiplicity ((2 ^ d : ℝ) - 2) = 1 ∧
      H.eigenvalueMultiplicity 0 = 2 ^ (d - 1) ∧
      H.eigenvalueMultiplicity (-2) = 2 ^ (d - 1) - 1 ∧
      H.adjEigenvalues ⟨0, by simp⟩ = (2 ^ d : ℝ) - 2 ∧
      H.adjEigenvalues ⟨2 ^ d - 1, by simp⟩ = -2 ∧
      hoffmanRatioBound (2 ^ d) (2 ^ d - 2) (-2) = 2 ∧
      H.shannonCapacity = 2 := by
  classical
  intro H
  let m := 2 ^ (d - 1)
  have hm2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [m] using this
  have h2m : 2 * m = 2 ^ d := by
    rw [← pow_succ' 2 (d - 1), Nat.sub_add_cancel (by omega)]
  have h2m2 : 2 * (m - 1) = 2 ^ d - 2 := by omega
  let iso := hypercubePowerIsoCocktailParty d hd
  have hSRG_CP := cocktailPartyGraph_isSRGWith hm2
  rw [h2m, h2m2] at hSRG_CP
  have hSRG : H.IsSRGWith (2 ^ d) (2 ^ d - 2) (2 ^ d - 4) (2 ^ d - 2) :=
    isSRGWith_of_iso iso hSRG_CP
  have htop_eig : (2 * ((m : ℝ) - 1)) = (2 ^ d : ℝ) - 2 := by
    have hm_real : 2 * (m : ℝ) = (2 ^ d : ℝ) := by exact_mod_cast h2m
    linarith
  have hm_top : H.eigenvalueMultiplicity ((2 ^ d : ℝ) - 2) = 1 := by
    rw [iso.eigenvalueMultiplicity_eq, ← htop_eig,
      ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      SimpleGraph.finrank_adjEuclideanEigenspace_cocktailPartyGraph_top hm2]
  have hm_zero : H.eigenvalueMultiplicity 0 = m := by
    rw [iso.eigenvalueMultiplicity_eq,
      ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      SimpleGraph.finrank_adjEuclideanEigenspace_cocktailPartyGraph_zero hm2]
  have hm_neg2 : H.eigenvalueMultiplicity (-2) = m - 1 := by
    rw [iso.eigenvalueMultiplicity_eq,
      ← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      SimpleGraph.finrank_adjEuclideanEigenspace_cocktailPartyGraph_neg_two hm2]
  have heig0 : H.adjEigenvalues ⟨0, by simp⟩ = (2 ^ d : ℝ) - 2 := by
    have h0 := distinctEigenvalues_zero_eq_degree hSRG.regular
    rw [distinctEigenvalues_zero_eq_max] at h0
    have hcast : ((2 ^ d - 2 : ℕ) : ℝ) = (2 ^ d : ℝ) - 2 := by
      have h2le : 2 ≤ 2 ^ d := by omega
      rw [Nat.cast_sub h2le]; push_cast; ring
    simpa [hcast] using h0
  have heig_last : H.adjEigenvalues ⟨2 ^ d - 1, by simp⟩ = -2 := by
    let last : Fin (Fintype.card (Fin d → Bool)) := ⟨2 ^ d - 1, by simp⟩
    have hlast_mem : H.adjEigenvalues last ∈ H.spectrumMultiset := by
      rw [H.spectrumMultiset_eq_map_adjEigenvalues]
      exact Multiset.mem_map.mpr ⟨last, Finset.mem_val.mpr (Finset.mem_univ last), rfl⟩
    have hcp_mem : H.adjEigenvalues last ∈ ((cocktailPartyGraph m).adjMatrix ℝ).charpoly.roots := by
      rw [← SimpleGraph.spectrumMultiset_def, ← iso.spectrumMultiset_eq]
      exact hlast_mem
    rw [SimpleGraph.mem_roots_charpoly_cocktailPartyGraph_iff hm2] at hcp_mem
    have hneg2_mem : (-2 : ℝ) ∈ H.spectrumMultiset := by
      rw [← Multiset.count_pos, H.count_spectrumMultiset_eq_eigenvalueMultiplicity, hm_neg2]
      omega
    rw [H.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hneg2_mem
    obtain ⟨j, _, hj⟩ := hneg2_mem
    have hle : H.adjEigenvalues last ≤ -2 :=
      hj ▸ H.adjEigenvalues_antitone
        (by change j.val ≤ 2 ^ d - 1; have := j.isLt; simp at this; omega)
    have hge : -2 ≤ H.adjEigenvalues last := by
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      rcases hcp_mem with h1 | h1 | h1 <;> linarith
    exact le_antisymm hle hge
  have hhoff : hoffmanRatioBound (2 ^ d) (2 ^ d - 2) (-2) = 2 := by
    rw [hoffmanRatioBound_def]
    have h2d : (2 : ℝ) ≤ (2 ^ d : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 ^ d)
    have hden : (2 ^ d : ℝ) - 2 - (-2) ≠ 0 := by linarith
    rw [div_eq_iff hden]
    push_cast; ring
  have hshannon : H.shannonCapacity = 2 := by
    have hub : H.shannonCapacity ≤ 2 := by
      have h1 := coro_Sha_Hoff_one hSRG.regular (by omega : 1 ≤ 2 ^ d - 2)
      have hlast_idx : distinctEigenvalues H
          ⟨numDistinctEigenvalues H - 1, Nat.sub_lt (one_le_numDistinctEigenvalues H) one_pos⟩ =
          -2 := by
        rw [distinctEigenvalues_last_eq_min]
        simpa using heig_last
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hlast_idx] at h1
      have h2le : 2 ≤ 2 ^ d := by omega
      have hcast : ((2 ^ d - 2 : ℕ) : ℝ) = (2 ^ d : ℝ) - 2 := by
        rw [Nat.cast_sub h2le]; push_cast; ring
      rwa [hcast, hhoff] at h1
    let u₀ : Fin d → Bool := fun _ ↦ false
    let u₁ : Fin d → Bool := fun _ ↦ true
    have hne : u₀ ≠ u₁ := fun h ↦ by simpa [u₀, u₁] using congrFun h ⟨0, by omega⟩
    have hnadj : ¬ H.Adj u₀ u₁ := by
      intro hadj
      rw [SimpleGraph.graphPower_adj, SimpleGraph.edist_hypercubeGraph, Nat.cast_le] at hadj
      have hhd : hammingDist u₀ u₁ = d := by
        rw [(hammingDist_eq_card_iff_forall_ne u₀ u₁).mpr (fun _ ↦ rfl), Fintype.card_fin]
      omega
    let S : Finset (Fin d → Bool) := {u₀, u₁}
    have hind : H.IsIndepSet (S : Set (Fin d → Bool)) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hnadj
      · exact fun h ↦ hnadj h.symm
      · exact (hxy rfl).elim
    have hcard2 : S.card = 2 := Finset.card_pair hne
    have hlb : (2 : ℝ) ≤ H.shannonCapacity := by
      have h2le : (2 : ℝ) ≤ (H.indepNum : ℝ) := by
        exact_mod_cast hcard2 ▸ hind.card_le_indepNum
      exact h2le.trans H.indepNum_le_shannonCapacity
    exact le_antisymm hub hlb
  exact ⟨hSRG, hm_top, hm_zero, hm_neg2, heig0, heig_last, hhoff, hshannon⟩

/-- **Cube `Q_3^2` example (Figure 2)**: `Q_3^2` is `SRG(8, 6; 4, 6)` with spectrum
`{6^1, 0^4, (-2)^3}` and Shannon capacity `Θ(Q_3^2) = 2`. -/
theorem hypercubeGraph_three_two_fig :
    let H := (hypercubeGraph 3).graphPower 2
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    H.IsSRGWith 8 6 4 6 ∧
      H.eigenvalueMultiplicity 6 = 1 ∧
      H.eigenvalueMultiplicity 0 = 4 ∧
      H.eigenvalueMultiplicity (-2) = 3 ∧
      H.shannonCapacity = 2 := by
  obtain ⟨h1, h2, h3, h4, _, _, _, h8⟩ := hypercubeGraph_power_capacity_and_spectrum 3 (by omega)
  norm_num at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4, h8⟩

end HypercubePower

/-! ### 3. Schläfli Complement (`q = 2`), McLaughlin Subconstituent (`q = 3`), and Non-Vacuity -/

section ConcreteSRGRealizations

private lemma srg_threeEigenvalues_shannonOne
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ mPos mNeg : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {r s : ℝ} (hr : SimpleGraph.srgEigPos k ℓ μ = r) (hs : SimpleGraph.srgEigNeg k ℓ μ = s)
    (hmNeg : G.eigenvalueMultiplicity s = mNeg) (hmSum : 1 + mPos + mNeg = n)
    (h1lt : 1 < mPos) (h2lt : mNeg < mPos) (htr_ne : (k : ℝ) - r + (mNeg : ℝ) * (s - r) ≠ 0) :
    ∃ hnum : numDistinctEigenvalues G = 3,
      distinctEigenvalues G ⟨0, by omega⟩ = (k : ℝ) ∧
      distinctEigenvalues G ⟨1, by omega⟩ = r ∧
      distinctEigenvalues G ⟨2, by omega⟩ = s ∧
      G.eigenvalueMultiplicity (k : ℝ) = 1 ∧
      G.eigenvalueMultiplicity r = mPos ∧
      G.eigenvalueMultiplicity s = mNeg ∧
      greedyShannonIndexSet G 1 = {⟨1, by omega⟩} ∧
      greedyShannonPoly G 1 =
        Polynomial.C (((k : ℝ) - r + (mNeg : ℝ) * (s - r))⁻¹) * (Polynomial.X - Polynomial.C r) ∧
      IsShannonPolynomial G 1 {⟨1, by omega⟩} (greedyShannonPoly G 1) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G 1)).rank = 1 + mNeg ∧
      G.shannonCapacity ≤ ((1 + mNeg : ℕ) : ℝ) := by
  have hthree := hG.hasThreeEigenvalues hμ hkn
  rw [hr, hs] at hthree
  have _ : Nonempty V := hthree.connected.nonempty
  have hm_k : G.eigenvalueMultiplicity (k : ℝ) = 1 := hG.eigenvalueMultiplicity_k hμ hkn
  have hsum := hG.sum_eigenvalueMultiplicity hμ hkn
  rw [hr, hs, hmNeg] at hsum
  have hm_r : G.eigenvalueMultiplicity r = mPos := by omega
  have hlt_sr : s < r := hthree.lt_left
  have hlt_rk : r < (k : ℝ) := hthree.lt_right
  have hset : distinctEigenvalueFinset G = {(k : ℝ), r, s} := by
    rw [distinctEigenvalueFinset_def, ← G.spectrumMultiset_def]
    ext θ
    simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hthree.mem_spectrum_imp θ, fun hθ ↦ by
      rcases hθ with rfl | rfl | rfl
      · exact hthree.mem_θ₀
      · exact hthree.mem_θ₁
      · exact hthree.mem_θ₂⟩
  have hnum : numDistinctEigenvalues G = 3 := by
    rw [numDistinctEigenvalues_def, hset,
      Finset.card_insert_of_notMem (by simp [hlt_rk.ne', (hlt_sr.trans hlt_rk).ne']),
      Finset.card_pair hlt_sr.ne']
  let i0 : Fin (numDistinctEigenvalues G) := ⟨0, by omega⟩
  let i1 : Fin (numDistinctEigenvalues G) := ⟨1, by omega⟩
  let i2 : Fin (numDistinctEigenvalues G) := ⟨2, by omega⟩
  have h21 : distinctEigenvalues G i2 < distinctEigenvalues G i1 :=
    distinctEigenvalues_strictAnti G (by change (1 : ℕ) < 2; omega)
  have h10 : distinctEigenvalues G i1 < distinctEigenvalues G i0 :=
    distinctEigenvalues_strictAnti G (by change (0 : ℕ) < 1; omega)
  have hm0 := distinctEigenvalues_mem G i0
  have hm1 := distinctEigenvalues_mem G i1
  have hm2 := distinctEigenvalues_mem G i2
  rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have he0 : distinctEigenvalues G i0 = (k : ℝ) := by
    rcases hm0 with g | g | g <;> rcases hm1 with h | h | h <;> rcases hm2 with f | f | f <;>
      first | exact g | (exfalso; linarith)
  have he2 : distinctEigenvalues G i2 = s := by
    rcases hm0 with g | g | g <;> rcases hm1 with h | h | h <;> rcases hm2 with f | f | f <;>
      first | exact f | (exfalso; linarith)
  have he1 : distinctEigenvalues G i1 = r := by
    rcases hm1 with h | h | h <;> first | exact h | (exfalso; linarith)
  have htop : topMultiplicityIndexSet G 1 = {i1} := by
    ext j
    simp only [topMultiplicityIndexSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Nat.lt_one_iff]
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj
    · have hjeq : j = i0 := Fin.ext hj
      subst hjeq
      have hne0 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have hpos : 0 < eigenRank G i0 := by
        rw [eigenRank_def]
        refine Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩⟩
        rw [he0, he1, hm_k, hm_r]
        exact h1lt
      exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun h ↦ absurd h hne0⟩
    · have hjeq : j = i1 := Fin.ext hj
      subst hjeq
      refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      rw [eigenRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _
      rcases (by omega : z.val = 0 ∨ z.val = 1 ∨ z.val = 2) with hz | hz | hz
      · have hzeq : z = i0 := Fin.ext hz
        rw [hzeq, he0, he1, hm_k, hm_r]
        omega
      · have hzeq : z = i1 := Fin.ext hz
        rw [hzeq]
        simp
      · have hzeq : z = i2 := Fin.ext hz
        rw [hzeq, he2, he1, hmNeg, hm_r]
        omega
    · have hjeq : j = i2 := Fin.ext hj
      subst hjeq
      have hne2 : i2 ≠ i1 := by simp [i2, i1, Fin.ext_iff]
      have hpos : 0 < eigenRank G i2 := by
        rw [eigenRank_def]
        refine Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩⟩
        rw [he2, he1, hmNeg, hm_r]
        exact h2lt
      exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun h ↦ absurd h hne2⟩
  have hpoly : monicSubsetPoly G {i1} = Polynomial.X - Polynomial.C r := by
    rw [monicSubsetPoly_def, Finset.prod_singleton, he1]
  have htr : monicSubsetTrace G (topMultiplicityIndexSet G 1) =
      (k : ℝ) - r + (mNeg : ℝ) * (s - r) := by
    rw [htop, monicSubsetTrace_def, hpoly]
    have hsum3 : (∑ j : Fin (numDistinctEigenvalues G),
          (G.eigenvalueMultiplicity (distinctEigenvalues G j) : ℝ) *
            (Polynomial.X - Polynomial.C r).eval (distinctEigenvalues G j)) =
        ∑ m : Fin 3,
          (G.eigenvalueMultiplicity (distinctEigenvalues G ⟨m.val, by omega⟩) : ℝ) *
            (Polynomial.X - Polynomial.C r).eval (distinctEigenvalues G ⟨m.val, by omega⟩) :=
      Fintype.sum_equiv (Fin.castOrderIso hnum).toEquiv _ _ fun j ↦ rfl
    rw [hsum3, Fin.sum_univ_three]
    change (G.eigenvalueMultiplicity (distinctEigenvalues G i0) : ℝ) *
          (Polynomial.X - Polynomial.C r).eval (distinctEigenvalues G i0) +
        (G.eigenvalueMultiplicity (distinctEigenvalues G i1) : ℝ) *
          (Polynomial.X - Polynomial.C r).eval (distinctEigenvalues G i1) +
        (G.eigenvalueMultiplicity (distinctEigenvalues G i2) : ℝ) *
          (Polynomial.X - Polynomial.C r).eval (distinctEigenvalues G i2) = _
    rw [he0, he1, he2, hm_k, hm_r, hmNeg]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_one, one_mul,
      sub_self, mul_zero, add_zero]
  have htr' : monicSubsetTrace G (topMultiplicityIndexSet G 1) ≠ 0 := by
    rw [htr]; exact htr_ne
  have hind_eq : greedyShannonIndexSet G 1 = {i1} := by
    rw [greedyShannonIndexSet_eq_topMultiplicityIndexSet G (by omega) htr', htop]
  have hpoly_eq : greedyShannonPoly G 1 =
      Polynomial.C (((k : ℝ) - r + (mNeg : ℝ) * (s - r))⁻¹) * (Polynomial.X - Polynomial.C r) := by
    rw [greedyShannonPoly_eq_topMultiplicityIndexSet G (by omega) htr', htr, htop, hpoly]
  have hsp : IsShannonPolynomial G 1 {i1} (greedyShannonPoly G 1) := by
    simpa [hind_eq] using greedyShannonPoly_isShannonPolynomial G (k := 1) (by omega)
  have hbd := shannonCapacity_graphPower_le_greedyShannonPoly G.isPartiallyWalkRegular_one
    (k := 1) (by omega)
  have hrank : (Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G 1)).rank = 1 + mNeg := by
    rw [hbd.2.2, hind_eq, Finset.sum_singleton, he1, hm_r, hG.card]
    omega
  have hcap : G.shannonCapacity ≤ ((1 + mNeg : ℕ) : ℝ) := by
    have hb := hbd.1
    rw [G.graphPower_one, hrank] at hb
    exact hb
  exact ⟨hnum, he0, he1, he2, hm_k, hm_r, hmNeg, hind_eq, hpoly_eq, hsp, hrank, hcap⟩

/-- **Complement of the Schläfli graph (`q = 2`, §4)**: realized explicitly by
`ellipticQuadricGraph (ZMod 2) 1 1`, giving `SRG(27, 10; 1, 5)` with exact spectrum
`{10^1, 1^{20}, (-5)^6}`, `1`-Shannon polynomial `(27)⁻¹ (1 - x)` of rank `7`, Shannon capacity
bound `Θ(G) ≤ 7`, and Haemers separation `R_ℝ(G) ≤ 7 < 9 = H_1 = ϑ(G)`. -/
theorem schlafliComplement_haemers_vs_hoffman :
    let G := ellipticQuadricGraph (ZMod 2) 1 1
    let _ : DecidableEq (QuadricPoint (ZMod 2) 1 1) := Classical.decEq _
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.IsSRGWith 27 10 1 5 ∧
      haemersMinRank ℝ G ≤ 7 ∧
      7 < 9 ∧
      hoffmanRatioBound 27 10 (-5) = 9 ∧
      G.lovaszTheta = 9 ∧
      (∃ hnum : numDistinctEigenvalues G = 3,
        distinctEigenvalues G ⟨0, by omega⟩ = 10 ∧
        distinctEigenvalues G ⟨1, by omega⟩ = 1 ∧
        distinctEigenvalues G ⟨2, by omega⟩ = -5 ∧
        greedyShannonIndexSet G 1 = {⟨1, by omega⟩} ∧
        IsShannonPolynomial G 1 {⟨1, by omega⟩} (greedyShannonPoly G 1)) ∧
      G.eigenvalueMultiplicity 10 = 1 ∧
      G.eigenvalueMultiplicity 1 = 20 ∧
      G.eigenvalueMultiplicity (-5) = 6 ∧
      greedyShannonPoly G 1 =
        Polynomial.C ((-27 : ℝ)⁻¹) * (Polynomial.X - Polynomial.C 1) ∧
      greedyShannonPoly G 1 =
        Polynomial.C ((27 : ℝ)⁻¹) * (1 - Polynomial.X) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G 1)).rank = 7 ∧
      G.shannonCapacity ≤ 7 := by
  intro G instEq instAdj
  have hQ : ∀ x y : ZMod 2, x ^ 2 + 1 * x * y + 1 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hSRG : G.IsSRGWith 27 10 1 5 := by
    simpa [G, ZMod.card] using ellipticQuadricGraph_isSRGWith (F := ZMod 2) hQ
  have hmain := ellipticQuadric_haemersMinRank_lt_hoffman (q := 2) (by omega) hSRG
  have hlov := isSRGWith_lovaszTheta_eq_hoffmanRatio hSRG (by omega) (by omega)
  have hr : SimpleGraph.srgEigPos 10 1 5 = 1 := by
    have h := srgEigPos_ellipticQuadric (q := 2) (by omega); norm_num at h; exact h
  have hs : SimpleGraph.srgEigNeg 10 1 5 = -5 := by
    have h := srgEigNeg_ellipticQuadric (q := 2) (by omega); norm_num at h; exact h
  have hmNeg : G.eigenvalueMultiplicity (-5) = 6 := by
    have h := eigenvalueMultiplicity_ellipticQuadric_neg (q := 2) (by omega) hSRG
    norm_num at h; exact h
  rw [hs] at hlov
  have hhoff : hoffmanRatioBound 27 10 (-5) = 9 := by
    rw [hoffmanRatioBound_def]; norm_num
  norm_num [hoffmanRatioBound_def] at hmain hlov
  obtain ⟨hnum, he0, he1, he2, hm_k, hm_r, hm_s, hind_eq, hpoly_eq, hsp, hrank, hcap⟩ :=
    srg_threeEigenvalues_shannonOne (mPos := 20) hSRG (by omega) (by omega) hr hs hmNeg rfl
      (by omega) (by omega) (by norm_num)
  norm_num at he0 hm_k hrank hcap
  rw [show ((10 : ℕ) : ℝ) - 1 + ((6 : ℕ) : ℝ) * (-5 - 1) = -27 by norm_num] at hpoly_eq
  have hpoly_alt : greedyShannonPoly G 1 = Polynomial.C ((27 : ℝ)⁻¹) * (1 - Polynomial.X) := by
    rw [hpoly_eq, inv_neg, Polynomial.C_neg, Polynomial.C_1]
    ring
  exact ⟨hSRG, hmain, by norm_num, hhoff, hlov, ⟨hnum, he0, he1, he2, hind_eq, hsp⟩,
    hm_k, hm_r, hm_s, hpoly_eq, hpoly_alt, hrank, hcap⟩

/-- **First subconstituent of the McLaughlin graph (`q = 3`, §4)**: realized explicitly by
`ellipticQuadricGraph (ZMod 3) 0 1`, giving `SRG(112, 30; 2, 10)` with exact spectrum
`{30^1, 2^{90}, (-10)^{21}}`, `1`-Shannon polynomial `(-224)⁻¹ (x - 2)` of rank `22`, Shannon
capacity bound `Θ(G) ≤ 22`, and Haemers separation `R_ℝ(G) ≤ 22 < 28 = H_1 = ϑ(G)`. -/
theorem mclaughlinSubconstituent_haemers_vs_hoffman :
    let G := ellipticQuadricGraph (ZMod 3) 0 1
    let _ : DecidableEq (QuadricPoint (ZMod 3) 0 1) := Classical.decEq _
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.IsSRGWith 112 30 2 10 ∧
      haemersMinRank ℝ G ≤ 22 ∧
      22 < 28 ∧
      hoffmanRatioBound 112 30 (-10) = 28 ∧
      G.lovaszTheta = 28 ∧
      (∃ hnum : numDistinctEigenvalues G = 3,
        distinctEigenvalues G ⟨0, by omega⟩ = 30 ∧
        distinctEigenvalues G ⟨1, by omega⟩ = 2 ∧
        distinctEigenvalues G ⟨2, by omega⟩ = -10 ∧
        greedyShannonIndexSet G 1 = {⟨1, by omega⟩} ∧
        IsShannonPolynomial G 1 {⟨1, by omega⟩} (greedyShannonPoly G 1)) ∧
      G.eigenvalueMultiplicity 30 = 1 ∧
      G.eigenvalueMultiplicity 2 = 90 ∧
      G.eigenvalueMultiplicity (-10) = 21 ∧
      greedyShannonPoly G 1 =
        Polynomial.C ((-224 : ℝ)⁻¹) * (Polynomial.X - Polynomial.C 2) ∧
      (Polynomial.aeval (G.adjMatrix ℝ) (greedyShannonPoly G 1)).rank = 22 ∧
      G.shannonCapacity ≤ 22 := by
  intro G instEq instAdj
  have hQ : ∀ x y : ZMod 3, x ^ 2 + 0 * x * y + 1 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hSRG : G.IsSRGWith 112 30 2 10 := by
    simpa [G, ZMod.card] using ellipticQuadricGraph_isSRGWith (F := ZMod 3) hQ
  have hmain := ellipticQuadric_haemersMinRank_lt_hoffman (q := 3) (by omega) hSRG
  have hlov := isSRGWith_lovaszTheta_eq_hoffmanRatio hSRG (by omega) (by omega)
  have hr : SimpleGraph.srgEigPos 30 2 10 = 2 := by
    have h := srgEigPos_ellipticQuadric (q := 3) (by omega); norm_num at h; exact h
  have hs : SimpleGraph.srgEigNeg 30 2 10 = -10 := by
    have h := srgEigNeg_ellipticQuadric (q := 3) (by omega); norm_num at h; exact h
  have hmNeg : G.eigenvalueMultiplicity (-10) = 21 := by
    have h := eigenvalueMultiplicity_ellipticQuadric_neg (q := 3) (by omega) hSRG
    norm_num at h; exact h
  rw [hs] at hlov
  have hhoff : hoffmanRatioBound 112 30 (-10) = 28 := by
    rw [hoffmanRatioBound_def]; norm_num
  norm_num [hoffmanRatioBound_def] at hmain hlov
  obtain ⟨hnum, he0, he1, he2, hm_k, hm_r, hm_s, hind_eq, hpoly_eq, hsp, hrank, hcap⟩ :=
    srg_threeEigenvalues_shannonOne (mPos := 90) hSRG (by omega) (by omega) hr hs hmNeg rfl
      (by omega) (by omega) (by norm_num)
  norm_num at he0 hm_k hrank hcap
  rw [show ((30 : ℕ) : ℝ) - 2 + ((21 : ℕ) : ℝ) * (-10 - 2) = -224 by norm_num] at hpoly_eq
  exact ⟨hSRG, hmain, by norm_num, hhoff, hlov, ⟨hnum, he0, he1, he2, hind_eq, hsp⟩,
    hm_k, hm_r, hm_s, hpoly_eq, hrank, hcap⟩

/-- **Joint non-vacuity witness**: for every finite field `F`, there exist parameters `(α, β)`
such that `ellipticQuadricGraph F α β` jointly satisfies all hypotheses of
`isSRGWith_lovaszTheta_eq_hoffmanRatio`, `isSRGWith_haemersMinRank_le_min`, and
`ellipticQuadric_haemersMinRank_lt_hoffman`. -/
theorem ellipticQuadric_joint_nonvacuity (F : Type*) [Field F] [Fintype F] :
    ∃ α β : F,
      let G := ellipticQuadricGraph F α β
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      let q := Fintype.card F
      2 ≤ q ∧
        G.IsSRGWith ((q ^ 3 + 1) * (q + 1)) (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1) ∧
        haemersMinRank ℝ G ≤ 1 + q * (q ^ 2 - q + 1) ∧
        ((1 + q * (q ^ 2 - q + 1) : ℕ) : ℝ) < G.lovaszTheta := by
  classical
  obtain ⟨α, β, hQ⟩ := exists_anisotropic_binary_quad F
  refine ⟨α, β, ?_⟩
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hSRG := ellipticQuadricGraph_isSRGWith hQ
  have hmain := ellipticQuadric_haemersMinRank_lt_hoffman hq2 hSRG
  have hdeg_lt : Fintype.card F * (Fintype.card F ^ 2 + 1) + 1 <
      (Fintype.card F ^ 3 + 1) * (Fintype.card F + 1) := by
    have h4 : 1 ≤ Fintype.card F ^ 4 := Nat.one_le_pow 4 _ (by omega)
    linarith [show (Fintype.card F ^ 3 + 1) * (Fintype.card F + 1) =
      Fintype.card F * (Fintype.card F ^ 2 + 1) + 1 + Fintype.card F ^ 4 by ring]
  have hlov := isSRGWith_lovaszTheta_eq_hoffmanRatio hSRG (Nat.succ_pos _) hdeg_lt
  rw [srgEigNeg_ellipticQuadric (by omega)] at hlov
  have hcast : ((Fintype.card F * (Fintype.card F ^ 2 + 1) : ℕ) : ℝ) =
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ 2 + 1) := by
    push_cast; ring
  rw [hcast] at hlov
  exact ⟨hq2, hSRG, hmain.1, hlov ▸ hmain.2.2⟩

end ConcreteSRGRealizations

end Papers.arxiv_2510_16151

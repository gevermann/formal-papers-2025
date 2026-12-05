module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13083.DistributedMH
public import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ProperColoring
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Mixing of Distributed Metropolis-Hastings for Hardcore and Potts Models

This module proves the two fast-mixing theorems for Algorithm 1 (Distributed Metropolis-Hastings)
from Section 3.1 and Appendix A of Joshua Z. Sobel, *Congested Clique Counting for Local Gibbs
Distributions* (`arXiv:2508.13083`):

1. **Hardcore model** (`hardcoreMixing`, Section 3.1, line 213): For any constant `0 ≤ α < 1`,
   any finite graph `G` with maximum degree `Δ ≥ 2`, and any fugacity `0 ≤ λ ≤ α / (Δ - 1)`,
   the hardcore distributed MH chain with activation probability `p = (1 - α) / (2 * (1 + α))`
   started at any independent set mixes within statistical distance `δ` in
   `⌈(log |V| - log δ) / p²⌉` steps.
2. **Potts model** (`pottsMixing`, Section 3.1, line 226 & Appendix A, lines 296–323): For any
   constant `α > 2`, any finite graph `G` with `q > α * Δ` colors, and any edge parameter
   `0 ≤ λ ≤ 1` (covering every inverse temperature `β ≥ 0` via `λ = exp(-β)` as well as proper
   `q`-colorings `β = ∞` via `λ = 0`), the Potts distributed MH chain with activation probability
   `p = min(1/2, (α - 2) / 6)` satisfies `t_mix(δ) ≤ ⌈(log |V| - log δ) / c(α)⌉` for an explicit
   constant `c(α) > 0` depending only on `α`.

Both proofs use Bubley–Dyer path coupling on Hamming distance
(`Cslib.Probability.MarkovChain.IsStationary.dist_le_of_pathCoupling_on` and
`Cslib.Probability.MarkovChain.IsStationary.mixingTime_le_of_pathCoupling`), unconditionally under
standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Shared Product-Distribution and Hamming-Distance Helpers -/

section Helpers

private theorem hammingDist_eq_sum_ite {V 𝒜 : Type*} [Fintype V] [DecidableEq 𝒜] (X Y : V → 𝒜) :
    (hammingDist X Y : ℝ) = ∑ v : V, if X v ≠ Y v then (1 : ℝ) else 0 := by
  simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

private theorem exists_unique_diff_of_hammingDist_eq_one {V 𝒜 : Type*} [Fintype V] [DecidableEq 𝒜]
    {X Y : V → 𝒜} (h : hammingDist X Y = 1) :
    ∃ v₀ : V, X v₀ ≠ Y v₀ ∧ ∀ u : V, u ≠ v₀ → X u = Y u := by
  have hcard : (Finset.univ.filter fun v : V ↦ X v ≠ Y v).card = 1 := h
  rcases Finset.card_eq_one.mp hcard with ⟨v₀, hv₀⟩
  refine ⟨v₀, ?_, ?_⟩
  · have hmem : v₀ ∈ Finset.univ.filter (fun v : V ↦ X v ≠ Y v) := by
      rw [hv₀]; exact Finset.mem_singleton_self v₀
    exact (Finset.mem_filter.mp hmem).2
  · intro u hu
    by_contra hne
    have hmem : u ∈ Finset.univ.filter (fun v : V ↦ X v ≠ Y v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
    rw [hv₀, Finset.mem_singleton] at hmem
    exact hu hmem

private theorem expect_pi_finset_indicator {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜]
    (q : V → PMF 𝒜) (S : Finset V) (P : V → 𝒜 → Prop) [∀ v, DecidablePred (P v)] :
    (∑ σ : V → 𝒜, (pi q σ).toReal *
        (if ∀ v ∈ S, P v (σ v) then (1 : ℝ) else 0)) =
      ∏ v ∈ S, ∑ a : 𝒜, (q v a).toReal * (if P v a then (1 : ℝ) else 0) := by
  let f : V → 𝒜 → ℝ := fun v a ↦ if v ∈ S then (if P v a then 1 else 0) else 1
  have hprod : ∀ σ : V → 𝒜,
      (if ∀ v ∈ S, P v (σ v) then (1 : ℝ) else 0) = ∏ v : V, f v (σ v) := by
    intro σ
    by_cases hall : ∀ v ∈ S, P v (σ v)
    · rw [ite_eq_left hall]
      symm
      refine Finset.prod_eq_one fun v _ ↦ ?_
      dsimp only [f]
      by_cases hv : v ∈ S
      · simp [hv, hall v hv]
      · simp [hv]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨v, hvS, hnot⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [f, hvS, hnot]
  simp_rw [hprod]
  rw [sum_pi_mul_prod]
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp [f, hv]
  · intro v _ hvS
    have hfv : ∀ a : 𝒜, f v a = 1 := fun a ↦ by simp [f, hvS]
    simp [hfv, sum_toReal]

private theorem expect_pi_cond_eq_le {V 𝒜 : Type*} [Fintype V] [DecidableEq V] [Fintype 𝒜]
    [DecidableEq 𝒜] (q : V → PMF 𝒜) (u : V) (f : ({w : V // w ≠ u} → 𝒜) → 𝒜) {B : ℝ}
    (hB : ∀ rest, (q u (f rest)).toReal ≤ B) :
    (∑ σ : V → 𝒜, (pi q σ).toReal *
        (if σ u = f (fun w ↦ σ w.1) then (1 : ℝ) else 0)) ≤ B := by
  let eSplit : (V → 𝒜) ≃ (𝒜 × ({w : V // w ≠ u} → 𝒜)) :=
    { toFun := fun σ ↦ (σ u, fun w ↦ σ w.1)
      invFun := fun p v ↦ if hv : v = u then p.1 else p.2 ⟨v, hv⟩
      left_inv := fun σ ↦ by
        funext v
        dsimp only
        by_cases hv : v = u
        · subst hv; simp
        · simp [hv]
      right_inv := fun ⟨a, rest⟩ ↦ by
        refine Prod.ext ?_ ?_
        · simp
        · funext ⟨w, hw⟩; simp [hw] }
  have hpi : ∀ p : 𝒜 × ({w : V // w ≠ u} → 𝒜),
      (pi q (eSplit.symm p)).toReal =
        (q u p.1).toReal * (pi (fun w : {w : V // w ≠ u} ↦ q w.1) p.2).toReal := by
    rintro ⟨a, rest⟩
    rw [pi_apply, pi_apply, ← ENNReal.toReal_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ q v (eSplit.symm (a, rest) v))
      (Finset.mem_univ u)]
    congr 1
    · simp [eSplit]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase u)]
      refine Finset.prod_nbij'
        (fun w ↦ ⟨w.1, Finset.ne_of_mem_erase w.2⟩)
        (fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
      intro w _
      have hne : w.1 ≠ u := Finset.ne_of_mem_erase w.2
      simp [eSplit, hne]
  have hsum :
      (∑ σ : V → 𝒜, (pi q σ).toReal * (if σ u = f (fun w ↦ σ w.1) then (1 : ℝ) else 0)) =
        ∑ p : 𝒜 × ({w : V // w ≠ u} → 𝒜),
          (pi q (eSplit.symm p)).toReal * (if p.1 = f p.2 then (1 : ℝ) else 0) :=
    (Fintype.sum_equiv eSplit.symm _ _ fun p ↦ by
      have h1 : eSplit.symm p u = p.1 := congrArg Prod.fst (eSplit.apply_symm_apply p)
      have h2 : (fun w : {w : V // w ≠ u} ↦ eSplit.symm p w.1) = p.2 :=
        congrArg Prod.snd (eSplit.apply_symm_apply p)
      rw [h1, h2]).symm
  rw [hsum, Fintype.sum_prod_type_right]
  calc
    (∑ rest : {w : V // w ≠ u} → 𝒜, ∑ a : 𝒜,
        (pi q (eSplit.symm (a, rest))).toReal * (if a = f rest then (1 : ℝ) else 0))
      = ∑ rest : {w : V // w ≠ u} → 𝒜,
          (pi (fun w : {w : V // w ≠ u} ↦ q w.1) rest).toReal * (q u (f rest)).toReal := by
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [Finset.sum_eq_single (f rest)]
        · rw [hpi (f rest, rest)]; simp [mul_comm]
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ ≤ ∑ rest : {w : V // w ≠ u} → 𝒜,
          (pi (fun w : {w : V // w ≠ u} ↦ q w.1) rest).toReal * B :=
        Finset.sum_le_sum fun rest _ ↦
          mul_le_mul_of_nonneg_left (hB rest) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, sum_toReal, one_mul]

private theorem pi_map_involution {V 𝒜 : Type*} [Fintype V] [Finite 𝒜]
    (q : V → PMF 𝒜) (Φ : (V → 𝒜) → (V → 𝒜))
    (hinv : Function.Involutive Φ) (hpres : ∀ σ v, q v (Φ σ v) = q v (σ v)) :
    (pi q).map Φ = pi q := by
  classical
  let _ := Fintype.ofFinite 𝒜
  ext τ
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Φ τ)]
  · rw [ite_eq_left (hinv τ).symm, pi_apply, pi_apply]
    exact Finset.prod_congr rfl fun v _ ↦ hpres τ v
  · intro σ _ hne
    rw [ite_eq_right]
    intro h; apply hne
    calc σ = Φ (Φ σ) := (hinv σ).symm
      _ = Φ τ := by rw [← h]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hdx : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
    calc
      1 - ((d : ℝ) + 1) * x ≤ (1 - (d : ℝ) * x) * (1 - x) := by nlinarith
      _ ≤ (1 - x) ^ d * (1 - x) := mul_le_mul_of_nonneg_right ih h1

end Helpers

section PottsMixing

/-- Constant activation probability `p(α) = min(1/2, (α - 2) / 6)` for the Potts distributed MH
chain when `q > α * Δ` and `α > 2`. -/
noncomputable def pottsActivationProb (α : ℝ) : ℝ≥0 :=
  Real.toNNReal (min (1 / 2) ((α - 2) / 6))

/-- Per-step contraction exponent `c(α) = p(α) * (α - 2) / (2 * α) > 0` for the Potts chain. -/
noncomputable def pottsContractionRate (α : ℝ) : ℝ :=
  (pottsActivationProb α : ℝ) * (α - 2) / (2 * α)

theorem pottsActivationProb_pos {α : ℝ} (hα : 2 < α) :
    0 < (pottsActivationProb α : ℝ) := by
  have hpos : 0 < min (1 / 2 : ℝ) ((α - 2) / 6) := lt_min (by norm_num) (by linarith)
  rw [pottsActivationProb, Real.coe_toNNReal _ hpos.le]
  exact hpos

theorem pottsActivationProb_le_half {α : ℝ} (hα : 2 < α) :
    (pottsActivationProb α : ℝ) ≤ 1 / 2 := by
  have hpos : 0 < min (1 / 2 : ℝ) ((α - 2) / 6) := lt_min (by norm_num) (by linarith)
  rw [pottsActivationProb, Real.coe_toNNReal _ hpos.le]
  exact min_le_left _ _

theorem pottsActivationProb_le_one {α : ℝ} (hα : 2 < α) :
    pottsActivationProb α ≤ 1 := by
  exact_mod_cast (pottsActivationProb_le_half hα).trans (by norm_num)

theorem pottsActivationProb_le_bound {α : ℝ} (hα : 2 < α) :
    (pottsActivationProb α : ℝ) ≤ (α - 2) / 6 := by
  have hpos : 0 < min (1 / 2 : ℝ) ((α - 2) / 6) := lt_min (by norm_num) (by linarith)
  rw [pottsActivationProb, Real.coe_toNNReal _ hpos.le]
  exact min_le_right _ _

theorem pottsContractionRate_pos {α : ℝ} (hα : 2 < α) :
    0 < pottsContractionRate α := by
  unfold pottsContractionRate
  have hp := pottsActivationProb_pos hα
  positivity

theorem pottsContractionRate_le_half {α : ℝ} (hα : 2 < α) :
    pottsContractionRate α ≤ 1 / 2 := by
  unfold pottsContractionRate
  rw [mul_div_assoc]
  have hp := pottsActivationProb_le_half hα
  have hfrac : (α - 2) / (2 * α) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hp0 := (pottsActivationProb_pos hα).le
  nlinarith

theorem pottsMRF_partitionFunction_pos_of_lt_q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq : G.maxDegree < q) (lam : ℝ≥0) :
    0 < (pottsMRF G q lam).partitionFunction := by
  rcases SimpleGraph.properColorings_nonempty G hq with ⟨σ, hσ⟩
  have hprop : G.IsProperColoring σ := (SimpleGraph.mem_properColorings G).mp hσ
  have hwt : (pottsMRF G q lam).configWeight σ = 1 := by
    rw [PairwiseMRF.configWeight_eq_prod]
    have hv : ∏ v : V, (pottsMRF G q lam).vertexWeight v (σ v) = 1 := by
      simp [pottsMRF_vertexWeight]
    have he : ∏ e ∈ G.edgeFinset, (pottsMRF G q lam).edgePotential σ e = 1 := by
      refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        have hne : σ u ≠ σ v := (SimpleGraph.isProperColoring_iff G).mp hprop u v huv
        simp [PairwiseMRF.edgePotential_mk, pottsMRF_edgeWeight, hne]
    rw [hv, he, mul_one]
  rw [PairwiseMRF.partitionFunction_eq_sum]
  calc
    (0 : ℝ≥0) < 1 := zero_lt_one
    _ = (pottsMRF G q lam).configWeight σ := hwt.symm
    _ ≤ ∑ τ : V → Fin q, (pottsMRF G q lam).configWeight τ :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ _)

/-! #### Appendix A Red-Blue Swap Coupling Helpers -/

private def swapRB {q : ℕ} (red blue : Fin q) : Option (Fin q) → Option (Fin q)
  | none => none
  | some c => some (if c = red then blue else if c = blue then red else c)

private theorem swapRB_involutive {q : ℕ} {red blue : Fin q} (hrb : red ≠ blue) :
    Function.Involutive (swapRB red blue) := by
  intro o
  cases o with
  | none => rfl
  | some c =>
    dsimp only [swapRB]
    by_cases h1 : c = red
    · subst h1; simp [hrb.symm]
    · by_cases h2 : c = blue
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem optProposalPMF_potts_some {V : Type*} (G : SimpleGraph V) {q : ℕ} [NeZero q]
    (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1) (v : V) (c : Fin q) :
    optProposalPMF (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) p v (some c) =
      (p : ℝ≥0∞) * (1 / (q : ℝ≥0∞)) := by
  rw [optProposalPMF_some _ _ hp]
  simp [pottsMRF_vertexWeight]

private theorem optProposalPMF_potts_swapRB {V : Type*} (G : SimpleGraph V) {q : ℕ} [NeZero q]
    (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1) (red blue : Fin q) (v : V) (o : Option (Fin q)) :
    optProposalPMF (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) p v (swapRB red blue o) =
      optProposalPMF (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) p v o := by
  cases o with
  | none => rfl
  | some c =>
    rw [swapRB, optProposalPMF_potts_some G lam hp, optProposalPMF_potts_some G lam hp]

/-- Type-1 active neighborhood `Ñ(v') = {u | G.Adj v' u ∧ dirC (v', u) = false}` from Appendix A
(line 307). -/
private def tildeN {V : Type*} (G : SimpleGraph V) (dirC : V × V → Bool) (v' u : V) : Prop :=
  G.Adj v' u ∧ dirC (v', u) = false

/-- Blocking condition for `u ∈ Ñ(v')` from Appendix A (lines 309–313): `u` proposes the same color
in both chains if it has a neighbor `w ≠ v'` that either has `(w, u)` type-1 active with
`X w ∈ {red, blue}`, or satisfies `w ∉ Ñ(v')`, `(w, u)` type-2 active, and
`σ w ∈ {some red, some blue}`. -/
private def pottsBlocked {V : Type*} {q : ℕ} (G : SimpleGraph V) (X : V → Fin q) (v' : V)
    (red blue : Fin q) (dirC : V × V → Bool) (symC : Sym2 V → Bool)
    (σ : V → Option (Fin q)) (u : V) : Prop :=
  ∃ w : V, w ≠ v' ∧ G.Adj w u ∧
    ((dirC (w, u) = false ∧ (X w = red ∨ X w = blue)) ∨
     (¬ tildeN G dirC v' w ∧ symC s(w, u) = false ∧ (σ w = some red ∨ σ w = some blue)))

/-- Appendix A coupled proposal map `σ ↦ σ^Y` for a fixed coin realization `(dirC, symC)`. -/
private noncomputable def pottsCoupledProp {V : Type*} {q : ℕ} (G : SimpleGraph V) (X : V → Fin q)
    (v' : V) (red blue : Fin q) (dirC : V × V → Bool) (symC : Sym2 V → Bool)
    (σ : V → Option (Fin q)) (u : V) : Option (Fin q) :=
  @ite _ (tildeN G dirC v' u ∧ ¬ pottsBlocked G X v' red blue dirC symC σ u)
    (Classical.propDecidable _) (swapRB red blue (σ u)) (σ u)

private theorem pottsCoupledProp_of_not_tildeN {V : Type*} {q : ℕ} (G : SimpleGraph V)
    (X : V → Fin q) (v' : V) (red blue : Fin q) (dirC : V × V → Bool) (symC : Sym2 V → Bool)
    (σ : V → Option (Fin q)) {u : V} (hu : ¬ tildeN G dirC v' u) :
    pottsCoupledProp G X v' red blue dirC symC σ u = σ u := by
  unfold pottsCoupledProp
  simp [hu]

private theorem pottsBlocked_congr_outside {V : Type*} {q : ℕ} (G : SimpleGraph V)
    (X : V → Fin q) (v' : V) (red blue : Fin q) (dirC : V × V → Bool) (symC : Sym2 V → Bool)
    {σ₁ σ₂ : V → Option (Fin q)} (h : ∀ w, ¬ tildeN G dirC v' w → σ₁ w = σ₂ w) (u : V) :
    pottsBlocked G X v' red blue dirC symC σ₁ u ↔ pottsBlocked G X v' red blue dirC symC σ₂ u := by
  unfold pottsBlocked
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    or_congr_right (and_congr_right fun hnt ↦ and_congr_right fun _ ↦ ?_)
  rw [h w hnt]

private theorem pottsCoupledProp_involutive {V : Type*} {q : ℕ} (G : SimpleGraph V)
    (X : V → Fin q) (v' : V) {red blue : Fin q} (hrb : red ≠ blue)
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) :
    Function.Involutive (pottsCoupledProp G X v' red blue dirC symC) := by
  intro σ
  have hblk : ∀ u, pottsBlocked G X v' red blue dirC symC
      (pottsCoupledProp G X v' red blue dirC symC σ) u ↔
      pottsBlocked G X v' red blue dirC symC σ u := fun u ↦
    pottsBlocked_congr_outside G X v' red blue dirC symC
      (fun w hw ↦ pottsCoupledProp_of_not_tildeN G X v' red blue dirC symC σ hw) u
  funext u
  unfold pottsCoupledProp
  split_ifs with h1 h2 h3
  · exact swapRB_involutive hrb (σ u)
  · exact absurd ⟨h1.1, fun hb ↦ h1.2 ((hblk u).mpr hb)⟩ h2
  · exact absurd ⟨h3.1, fun hb ↦ h3.2 ((hblk u).mp hb)⟩ h1
  · rfl

/-- **Appendix A Case A (line 316)**: every vertex `v ∉ Ñ(v') ∪ {v'}` transitions identically in
both coupled Potts chains. -/
private theorem pottsCoupled_eq_outside {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} {X Y : V → Fin q} {v' : V}
    (heq : ∀ u, u ≠ v' → X u = Y u)
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) (σ : V → Option (Fin q))
    {v : V} (hvne : v ≠ v') (hvnot : ¬ tildeN G dirC v' v) :
    let σY := pottsCoupledProp G X v' (X v') (Y v') dirC symC σ
    pottsCoinUpdate G X σ dirC symC v = pottsCoinUpdate G Y σY dirC symC v := by
  intro σY
  have hXv : X v = Y v := heq v hvne
  have hσv : σY v = σ v := pottsCoupledProp_of_not_tildeN G X v' (X v') (Y v') dirC symC σ hvnot
  have hedge : ∀ w : V, G.Adj v w →
      pottsCoinEdgeAccept X σ dirC symC v w = pottsCoinEdgeAccept Y σY dirC symC v w := by
    intro w hvw
    have hc1 : (match σ w with | none => true | some sw => decide (X v ≠ sw) || dirC (v, w)) =
        (match σY w with | none => true | some sw => decide (Y v ≠ sw) || dirC (v, w)) := by
      rw [hXv]
      by_cases hσw : σY w = σ w
      · rw [hσw]
      · have hcond : tildeN G dirC v' w ∧ ¬ pottsBlocked G X v' (X v') (Y v') dirC symC σ w := by
          by_contra hnot
          exact hσw (by unfold σY pottsCoupledProp; simp [hnot])
        have hswap : σY w = swapRB (X v') (Y v') (σ w) := by
          unfold σY pottsCoupledProp; simp [hcond]
        cases hsw : σ w with
        | none => rw [hswap, hsw, swapRB]
        | some sw =>
          have hsw_rb : sw = X v' ∨ sw = Y v' := by
            by_contra hnotrb
            push Not at hnotrb
            apply hσw
            rw [hswap, hsw, swapRB, ite_eq_right hnotrb.1, ite_eq_right hnotrb.2]
          by_cases hd : dirC (v, w) = true
          · rw [hswap, hsw, swapRB, hd]; simp
          · have hdf : dirC (v, w) = false := Bool.eq_false_iff.mpr hd
            have hXnotrb : X v ≠ X v' ∧ X v ≠ Y v' := by
              constructor <;> intro hXeq <;> apply hcond.2 <;>
                exact ⟨v, hvne, hvw, Or.inl ⟨hdf, by simp [hXeq]⟩⟩
            have hsw'_rb : (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = X v' ∨
                (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = Y v' := by
              rcases hsw_rb with rfl | rfl <;> simp
            have hne1 : Y v ≠ sw := by
              rw [← hXv]; rcases hsw_rb with rfl | rfl <;> [exact hXnotrb.1; exact hXnotrb.2]
            have hne2 : Y v ≠ (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) := by
              rw [← hXv]
              rcases hsw'_rb with h | h <;> rw [h] <;> [exact hXnotrb.1; exact hXnotrb.2]
            rw [hswap, hsw, swapRB]
            simp [hne1, hne2]
    have hc2 : (match σ v with | none => true | some su => decide (X w ≠ su) || dirC (w, v)) =
        (match σY v with | none => true | some su => decide (Y w ≠ su) || dirC (w, v)) := by
      rw [hσv]
      by_cases hwv' : w = v'
      · subst hwv'
        have hdt : dirC (w, v) = true := by
          by_contra hd
          exact hvnot ⟨hvw.symm, Bool.eq_false_iff.mpr hd⟩
        cases σ v <;> simp [hdt]
      · rw [heq w hwv']
    have hc3 :
        (match σ v, σ w with
          | some su, some sw => decide (su ≠ sw) || symC s(v, w) | _, _ => true) =
        (match σY v, σY w with
          | some su, some sw => decide (su ≠ sw) || symC s(v, w) | _, _ => true) := by
      rw [hσv]
      by_cases hσw : σY w = σ w
      · rw [hσw]
      · have hcond : tildeN G dirC v' w ∧ ¬ pottsBlocked G X v' (X v') (Y v') dirC symC σ w := by
          by_contra hnot
          exact hσw (by unfold σY pottsCoupledProp; simp [hnot])
        have hswap : σY w = swapRB (X v') (Y v') (σ w) := by
          unfold σY pottsCoupledProp; simp [hcond]
        cases hsu : σ v with
        | none => rfl
        | some su =>
          cases hsw : σ w with
          | none => rw [hswap, hsw, swapRB]
          | some sw =>
            have hsw_rb : sw = X v' ∨ sw = Y v' := by
              by_contra hnotrb
              push Not at hnotrb
              apply hσw
              rw [hswap, hsw, swapRB, ite_eq_right hnotrb.1, ite_eq_right hnotrb.2]
            by_cases hs : symC s(v, w) = true
            · rw [hswap, hsw, swapRB, hs]; simp
            · have hsf : symC s(v, w) = false := Bool.eq_false_iff.mpr hs
              have hsunot : su ≠ X v' ∧ su ≠ Y v' := by
                constructor <;> intro hseq <;> apply hcond.2 <;>
                  exact ⟨v, hvne, hvw, Or.inr ⟨hvnot, hsf, by simp [hsu, hseq]⟩⟩
              have hsw'_rb : (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = X v' ∨
                  (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = Y v' := by
                rcases hsw_rb with rfl | rfl <;> simp
              have hne1 : su ≠ sw := by
                rcases hsw_rb with rfl | rfl <;> [exact hsunot.1; exact hsunot.2]
              have hne2 : su ≠ (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) := by
                rcases hsw'_rb with h | h <;> rw [h] <;> [exact hsunot.1; exact hsunot.2]
              rw [hswap, hsw, swapRB]
              simp [hne1, hne2]
    exact pottsCoinEdgeAccept_congr hc1 hc2 hc3
  cases hσv' : σ v with
  | none =>
    rw [pottsCoinUpdate_none G X σ dirC symC hσv',
      pottsCoinUpdate_none G Y σY dirC symC (hσv.trans hσv'), hXv]
  | some c =>
    rw [pottsCoinUpdate_some G X σ dirC symC hσv',
      pottsCoinUpdate_some G Y σY dirC symC (hσv.trans hσv'), hXv]
    have hiff : (∀ w : V, G.Adj v w → pottsCoinEdgeAccept X σ dirC symC v w = true) ↔
        (∀ w : V, G.Adj v w → pottsCoinEdgeAccept Y σY dirC symC v w = true) :=
      forall_congr' fun w ↦ forall_congr' fun hw ↦ by rw [hedge w hw]
    simp only [hiff]

/-- **Appendix A Case B (line 318)**: for any `u ∈ Ñ(v')`, conditioned on `(dirC, symC)` and
proposals on `V \ {u}`, there is at most one color `c` such that `σ u = some c` can cause
`X'_u ≠ Y'_u`. -/
private theorem pottsCoupled_nbr_single_bad_color {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} {X Y : V → Fin q} {v' : V} (hrb : X v' ≠ Y v')
    (heq : ∀ u, u ≠ v' → X u = Y u)
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) {u : V} (hu : tildeN G dirC v' u) :
    ∃ bad : ({w : V // w ≠ u} → Option (Fin q)) → Fin q,
      ∀ σ : V → Option (Fin q),
        let σY := pottsCoupledProp G X v' (X v') (Y v') dirC symC σ
        pottsCoinUpdate G X σ dirC symC u ≠ pottsCoinUpdate G Y σY dirC symC u →
          σ u = some (bad (fun w ↦ σ w.1)) := by
  classical
  have hune : u ≠ v' := (G.ne_of_adj hu.1).symm
  let ext (rest : {w : V // w ≠ u} → Option (Fin q)) (v : V) : Option (Fin q) :=
    if hv : v = u then none else rest ⟨v, hv⟩
  let bad : ({w : V // w ≠ u} → Option (Fin q)) → Fin q := fun rest ↦
    if hblk : pottsBlocked G X v' (X v') (Y v') dirC symC (ext rest) u then
      let w := hblk.choose
      if dirC (w, u) = false ∧ (X w = X v' ∨ X w = Y v') then
        if X w = X v' then Y v' else X v'
      else
        if ext rest w = some (X v') then Y v' else X v'
    else
      Y v'
  refine ⟨bad, fun σ hdiff ↦ ?_⟩
  set σY := pottsCoupledProp G X v' (X v') (Y v') dirC symC σ
  -- `pottsBlocked` at `u` does not depend on `σ u` since `u ∈ Ñ(v')`.
  have hblk_eq :
      pottsBlocked G X v' (X v') (Y v') dirC symC σ u ↔
        pottsBlocked G X v' (X v') (Y v') dirC symC (ext (fun w ↦ σ w.1)) u := by
    refine pottsBlocked_congr_outside G X v' (X v') (Y v') dirC symC (fun w hnt ↦ ?_) u
    have hwu : w ≠ u := fun h ↦ hnt (h ▸ hu)
    simp [ext, hwu]
  -- First show `σ u ∈ {some (X v'), some (Y v')}`.
  have hXu : X u = Y u := heq u hune
  have hsu_rb : σ u = some (X v') ∨ σ u = some (Y v') := by
    cases hsu : σ u with
    | none =>
      exfalso; apply hdiff
      have hσYu : σY u = none := by
        unfold σY pottsCoupledProp; split_ifs <;> simp [hsu, swapRB]
      rw [pottsCoinUpdate_none G X σ dirC symC hsu, pottsCoinUpdate_none G Y σY dirC symC hσYu, hXu]
    | some c =>
      by_contra hnotrb
      push Not at hnotrb
      have hc1 : c ≠ X v' := fun h ↦ hnotrb.1 (congrArg some h)
      have hc2 : c ≠ Y v' := fun h ↦ hnotrb.2 (congrArg some h)
      have hσYu : σY u = some c := by
        unfold σY pottsCoupledProp
        split_ifs
        · simp [hsu, swapRB, hc1, hc2]
        · exact hsu
      apply hdiff
      have hedge : ∀ w : V, G.Adj u w →
          pottsCoinEdgeAccept X σ dirC symC u w = pottsCoinEdgeAccept Y σY dirC symC u w := by
        intro w huw
        have h1 : (match σ w with | none => true | some sw => decide (X u ≠ sw) || dirC (u, w)) =
            (match σY w with | none => true | some sw => decide (Y u ≠ sw) || dirC (u, w)) := by
          rw [hXu]
          by_cases hσw : σY w = σ w
          · rw [hσw]
          · have hcond :
                tildeN G dirC v' w ∧ ¬ pottsBlocked G X v' (X v') (Y v') dirC symC σ w := by
              by_contra hnot; exact hσw (by unfold σY pottsCoupledProp; simp [hnot])
            have hswap : σY w = swapRB (X v') (Y v') (σ w) := by
              unfold σY pottsCoupledProp; simp [hcond]
            cases hsw : σ w with
            | none => rw [hswap, hsw, swapRB]
            | some sw =>
              have hsw_rb : sw = X v' ∨ sw = Y v' := by
                by_contra hnot; push Not at hnot; apply hσw
                rw [hswap, hsw, swapRB, ite_eq_right hnot.1, ite_eq_right hnot.2]
              by_cases hd : dirC (u, w) = true
              · rw [hswap, hsw, swapRB, hd]; simp
              · have hdf : dirC (u, w) = false := Bool.eq_false_iff.mpr hd
                have hXnotrb : X u ≠ X v' ∧ X u ≠ Y v' := by
                  constructor <;> intro hXeq <;> apply hcond.2 <;>
                    exact ⟨u, hune, huw, Or.inl ⟨hdf, by simp [hXeq]⟩⟩
                have hsw'_rb :
                    (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = X v' ∨
                    (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = Y v' := by
                  rcases hsw_rb with rfl | rfl <;> simp
                have hne1 : Y u ≠ sw := by
                  rw [← hXu]; rcases hsw_rb with rfl | rfl <;> [exact hXnotrb.1; exact hXnotrb.2]
                have hne2 : Y u ≠ (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) := by
                  rw [← hXu]
                  rcases hsw'_rb with h | h <;> rw [h] <;> [exact hXnotrb.1; exact hXnotrb.2]
                rw [hswap, hsw, swapRB]; simp [hne1, hne2]
        have h2 : (match σ u with | none => true | some su => decide (X w ≠ su) || dirC (w, u)) =
            (match σY u with | none => true | some su => decide (Y w ≠ su) || dirC (w, u)) := by
          rw [hsu, hσYu]
          by_cases hwv' : w = v'
          · subst hwv'; simp [hc1.symm, hc2.symm]
          · rw [heq w hwv']
        have h3 :
            (match σ w with | none => true | some sw => decide (c ≠ sw) || symC s(u, w)) =
            (match σY w with | none => true | some sw => decide (c ≠ sw) || symC s(u, w)) := by
          by_cases hσw : σY w = σ w
          · rw [hσw]
          · have hcond :
                tildeN G dirC v' w ∧ ¬ pottsBlocked G X v' (X v') (Y v') dirC symC σ w := by
              by_contra hnot; exact hσw (by unfold σY pottsCoupledProp; simp [hnot])
            have hswap : σY w = swapRB (X v') (Y v') (σ w) := by
              unfold σY pottsCoupledProp; simp [hcond]
            cases hsw : σ w with
            | none => rw [hswap, hsw, swapRB]
            | some sw =>
              have hsw_rb : sw = X v' ∨ sw = Y v' := by
                by_contra hnot; push Not at hnot; apply hσw
                rw [hswap, hsw, swapRB, ite_eq_right hnot.1, ite_eq_right hnot.2]
              have hsw'_rb :
                  (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = X v' ∨
                  (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) = Y v' := by
                rcases hsw_rb with rfl | rfl <;> simp
              have hne1 : c ≠ sw := by rcases hsw_rb with rfl | rfl <;> [exact hc1; exact hc2]
              have hne2 : c ≠ (if sw = X v' then Y v' else if sw = Y v' then X v' else sw) := by
                rcases hsw'_rb with h | h <;> rw [h] <;> [exact hc1; exact hc2]
              rw [hswap, hsw, swapRB]; simp [hne1, hne2]
        have h3' :
            (match σ u, σ w with
              | some su, some sw => decide (su ≠ sw) || symC s(u, w) | _, _ => true) =
            (match σY u, σY w with
              | some su, some sw => decide (su ≠ sw) || symC s(u, w) | _, _ => true) := by
          rw [hsu, hσYu]
          cases hsw1 : σ w <;> cases hsw2 : σY w <;> simp only [hsw1, hsw2] at h3 ⊢ <;> exact h3
        exact pottsCoinEdgeAccept_congr h1 h2 h3'
      have hiff : (∀ w : V, G.Adj u w → pottsCoinEdgeAccept X σ dirC symC u w = true) ↔
          (∀ w : V, G.Adj u w → pottsCoinEdgeAccept Y σY dirC symC u w = true) :=
        forall_congr' fun w ↦ forall_congr' fun hw ↦ by rw [hedge w hw]
      rw [pottsCoinUpdate_some G X σ dirC symC hsu, pottsCoinUpdate_some G Y σY dirC symC hσYu, hXu]
      simp only [hiff]
  -- Now eliminate one of the two colors `{X v', Y v'}` in each branch of `bad`.
  by_cases hblk : pottsBlocked G X v' (X v') (Y v') dirC symC (ext (fun w ↦ σ w.1)) u
  · have hblkσ : pottsBlocked G X v' (X v') (Y v') dirC symC σ u := hblk_eq.mpr hblk
    have hσYu : σY u = σ u := by unfold σY pottsCoupledProp; simp [hblkσ]
    set w := hblk.choose
    have hwSpec := hblk.choose_spec
    have hwne : w ≠ v' := hwSpec.1
    have hwadj : G.Adj w u := hwSpec.2.1
    have hXw : X w = Y w := heq w hwne
    by_cases hc1 : dirC (w, u) = false ∧ (X w = X v' ∨ X w = Y v')
    · -- Witness of Clause 1 rejects `σ u = some (X w)` in both chains.
      have hbad_eq : bad (fun z ↦ σ z.1) = if X w = X v' then Y v' else X v' := by
        simp only [bad, dite_eq_left hblk]
        exact ite_eq_left hc1
      rw [hbad_eq]
      have hnotXw : σ u ≠ some (X w) := by
        intro hsu
        apply hdiff
        have hrejX : pottsCoinEdgeAccept X σ dirC symC u w = false :=
          pottsCoinEdgeAccept_eq_false_of_dir hsu hc1.1
        have hrejY : pottsCoinEdgeAccept Y σY dirC symC u w = false :=
          pottsCoinEdgeAccept_eq_false_of_dir (hσYu.trans (hsu.trans (congrArg some hXw))) hc1.1
        have hXstay : pottsCoinUpdate G X σ dirC symC u = X u := by
          rw [pottsCoinUpdate_some G X σ dirC symC hsu]
          exact ite_eq_right fun hall ↦ by simpa [hrejX] using hall w hwadj.symm
        have hYstay : pottsCoinUpdate G Y σY dirC symC u = Y u := by
          rw [pottsCoinUpdate_some G Y σY dirC symC (hσYu.trans hsu)]
          exact ite_eq_right fun hall ↦ by simpa [hrejY] using hall w hwadj.symm
        rw [hXstay, hYstay, hXu]
      rcases hc1.2 with h1 | h2
      · rw [ite_eq_left h1]
        rcases hsu_rb with h | h
        · exact absurd (h.trans (congrArg some h1.symm)) hnotXw
        · exact h
      · have hne1 : X w ≠ X v' := by rw [h2]; exact hrb.symm
        rw [ite_eq_right hne1]
        rcases hsu_rb with h | h
        · exact h
        · exact absurd (h.trans (congrArg some h2.symm)) hnotXw
    · -- Witness of Clause 2 rejects `σ u = σ w` in both chains.
      have hc2 : ¬ tildeN G dirC v' w ∧ symC s(w, u) = false ∧
          (ext (fun z ↦ σ z.1) w = some (X v') ∨ ext (fun z ↦ σ z.1) w = some (Y v')) :=
        hwSpec.2.2.resolve_left hc1
      have hwu : w ≠ u := fun h ↦ hc2.1 (h ▸ hu)
      have hσw_eq : σ w = ext (fun z ↦ σ z.1) w := by simp [ext, hwu]
      have hσYw : σY w = σ w :=
        pottsCoupledProp_of_not_tildeN G X v' (X v') (Y v') dirC symC σ hc2.1
      have hbad_eq : bad (fun z ↦ σ z.1) =
          if ext (fun z ↦ σ z.1) w = some (X v') then Y v' else X v' := by
        simp only [bad, dite_eq_left hblk]
        exact ite_eq_right hc1
      rw [hbad_eq]
      have hnotσw : ∀ c : Fin q, ext (fun z ↦ σ z.1) w = some c → σ u ≠ some c := by
        intro c hcw hsu
        apply hdiff
        have hsymF : symC s(u, w) = false := by rw [Sym2.eq_swap]; exact hc2.2.1
        have hrejX : pottsCoinEdgeAccept X σ dirC symC u w = false :=
          pottsCoinEdgeAccept_eq_false_of_sym hsu (hσw_eq.trans hcw) hsymF
        have hrejY : pottsCoinEdgeAccept Y σY dirC symC u w = false :=
          pottsCoinEdgeAccept_eq_false_of_sym (hσYu.trans hsu)
            (hσYw.trans (hσw_eq.trans hcw)) hsymF
        have hXstay : pottsCoinUpdate G X σ dirC symC u = X u := by
          rw [pottsCoinUpdate_some G X σ dirC symC hsu]
          exact ite_eq_right fun hall ↦ by simpa [hrejX] using hall w hwadj.symm
        have hYstay : pottsCoinUpdate G Y σY dirC symC u = Y u := by
          rw [pottsCoinUpdate_some G Y σY dirC symC (hσYu.trans hsu)]
          exact ite_eq_right fun hall ↦ by simpa [hrejY] using hall w hwadj.symm
        rw [hXstay, hYstay, hXu]
      rcases hc2.2.2 with h1 | h2
      · rw [ite_eq_left h1]
        rcases hsu_rb with h | h
        · exact absurd h (hnotσw (X v') h1)
        · exact h
      · have hne1 : ext (fun z ↦ σ z.1) w ≠ some (X v') := by
          rw [h2]; exact fun h ↦ hrb.symm (Option.some.inj h)
        rw [ite_eq_right hne1]
        rcases hsu_rb with h | h
        · exact h
        · exact absurd h (hnotσw (Y v') h2)
  · -- Unblocked: `u` swaps `X v' ↔ Y v'`, so `σ u = some (X v')` rejects `(v', u)` in both chains.
    have hblkσ : ¬ pottsBlocked G X v' (X v') (Y v') dirC symC σ u := fun h ↦ hblk (hblk_eq.mp h)
    have hbad_eq : bad (fun w ↦ σ w.1) = Y v' := by simp [bad, hblk]
    rw [hbad_eq]
    rcases hsu_rb with hred | hblue
    · exfalso; apply hdiff
      have hσYu : σY u = some (Y v') := by
        unfold σY pottsCoupledProp
        rw [ite_eq_left ⟨hu, hblkσ⟩, hred, swapRB]; simp
      have hrejX : pottsCoinEdgeAccept X σ dirC symC u v' = false :=
        pottsCoinEdgeAccept_eq_false_of_dir hred hu.2
      have hrejY : pottsCoinEdgeAccept Y σY dirC symC u v' = false :=
        pottsCoinEdgeAccept_eq_false_of_dir hσYu hu.2
      have hXstay : pottsCoinUpdate G X σ dirC symC u = X u := by
        rw [pottsCoinUpdate_some G X σ dirC symC hred]
        exact ite_eq_right fun hall ↦ by simpa [hrejX] using hall v' hu.1.symm
      have hYstay : pottsCoinUpdate G Y σY dirC symC u = Y u := by
        rw [pottsCoinUpdate_some G Y σY dirC symC hσYu]
        exact ite_eq_right fun hall ↦ by simpa [hrejY] using hall v' hu.1.symm
      rw [hXstay, hYstay, hXu]
    · exact hblue

/-- **Appendix A Case C (line 320)**: `v'` agrees in both coupled Potts chains whenever it proposes
a color `c` absent from its neighbors and every neighbor avoids proposing `{X v', Y v', c}`. -/
private theorem pottsCoupled_v0_agree_of_good {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} {X Y : V → Fin q} {v' : V}
    (heq : ∀ u, u ≠ v' → X u = Y u)
    (dirC : V × V → Bool) (symC : Sym2 V → Bool) (σ : V → Option (Fin q))
    {c : Fin q} (hσv : σ v' = some c)
    (hcal : ∀ w ∈ G.neighborFinset v', X w ≠ c)
    (hnbrs : ∀ w ∈ G.neighborFinset v',
      σ w ≠ some (X v') ∧ σ w ≠ some (Y v') ∧ σ w ≠ some c) :
    let σY := pottsCoupledProp G X v' (X v') (Y v') dirC symC σ
    pottsCoinUpdate G X σ dirC symC v' = pottsCoinUpdate G Y σY dirC symC v' := by
  intro σY
  have hv'not : ¬ tildeN G dirC v' v' := fun h ↦ G.loopless.irrefl v' h.1
  have hσYv' : σY v' = some c := by
    dsimp only [σY]
    rw [pottsCoupledProp_of_not_tildeN G X v' (X v') (Y v') dirC symC σ hv'not, hσv]
  have haccX : ∀ w : V, G.Adj v' w → pottsCoinEdgeAccept X σ dirC symC v' w = true := by
    intro w hw
    have hwm : w ∈ G.neighborFinset v' := (G.mem_neighborFinset v' w).mpr hw
    rcases hnbrs w hwm with ⟨hn1, _, hn3⟩
    exact pottsCoinEdgeAccept_eq_true_of_ne hσv (hcal w hwm) hn1 hn3
  have haccY : ∀ w : V, G.Adj v' w → pottsCoinEdgeAccept Y σY dirC symC v' w = true := by
    intro w hw
    have hwm : w ∈ G.neighborFinset v' := (G.mem_neighborFinset v' w).mpr hw
    rcases hnbrs w hwm with ⟨hn1, hn2, hn3⟩
    have hYw : Y w = X w := (heq w (G.ne_of_adj hw).symm).symm
    have hσYw : σY w = σ w := by
      unfold σY pottsCoupledProp
      split_ifs
      · cases hsw : σ w with
        | none => rfl
        | some sw =>
          have h1 : sw ≠ X v' := fun h ↦ hn1 (hsw.trans (congrArg some h))
          have h2 : sw ≠ Y v' := fun h ↦ hn2 (hsw.trans (congrArg some h))
          simp [swapRB, h1, h2]
      · rfl
    exact pottsCoinEdgeAccept_eq_true_of_ne hσYv' (hYw.symm ▸ hcal w hwm)
      (hσYw.symm ▸ hn2) (hσYw.symm ▸ hn3)
  rw [pottsCoinUpdate_some G X σ dirC symC hσv, pottsCoinUpdate_some G Y σY dirC symC hσYv',
    ite_eq_left haccX, ite_eq_left haccY]

/-- One-step path-coupling contraction for the Potts distributed Metropolis-Hastings chain
(Appendix A, lines 296–323). -/
theorem exists_coupling_pottsMH {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) {α : ℝ} (hα : 2 < α)
    (hq : α * (G.maxDegree : ℝ) < (q : ℝ)) {lam : ℝ≥0} (hlam : lam ≤ 1)
    {X Y : V → Fin q} (hXY : hammingDist X Y = 1) :
    let p := pottsActivationProb α
    ∃ ω : PMF ((V → Fin q) × (V → Fin q)),
      ω.map Prod.fst = pottsMH G q lam p X ∧
      ω.map Prod.snd = pottsMH G q lam p Y ∧
      (∑ xy : (V → Fin q) × (V → Fin q), (ω xy).toReal * (hammingDist xy.1 xy.2 : ℝ)) ≤
        (1 - pottsContractionRate α) * (hammingDist X Y : ℝ) := by
  classical
  intro p
  have hp1 : p ≤ 1 := pottsActivationProb_le_one hα
  have hp_pos : 0 < (p : ℝ) := pottsActivationProb_pos hα
  have hp_half : (p : ℝ) ≤ 1 / 2 := pottsActivationProb_le_half hα
  have hp_bound : (p : ℝ) ≤ (α - 2) / 6 := pottsActivationProb_le_bound hα
  rcases exists_unique_diff_of_hammingDist_eq_one hXY with ⟨v', hv'ne, heq⟩
  let qProp := optProposalPMF (pottsMRF G q lam) (potts_vertexWeight_pos G q lam) p
  let Φ (dirC : V × V → Bool) (symC : Sym2 V → Bool) :=
    pottsCoupledProp G X v' (X v') (Y v') dirC symC
  let ω : PMF ((V → Fin q) × (V → Fin q)) :=
    (pi (fun _ : V × V ↦ coinPMF lam)).bind fun dirC ↦
      (pi (fun _ : Sym2 V ↦ coinPMF lam)).bind fun symC ↦
        (pi qProp).map fun σ ↦
          (pottsCoinUpdate G X σ dirC symC, pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC)
  refine ⟨ω, ?_, ?_, ?_⟩
  · rw [pottsMH_eq_pottsCoinStep G hq2 hlam p X, pottsCoinStep_eq_bind]
    simp only [ω, PMF.map_bind, PMF.map_comp]
    rfl
  · rw [pottsMH_eq_pottsCoinStep G hq2 hlam p Y, pottsCoinStep_eq_bind]
    simp only [ω, PMF.map_bind, PMF.map_comp]
    congr 1; funext dirC; congr 1; funext symC
    have hΦ : (pi qProp).map (Φ dirC symC) = pi qProp :=
      pi_map_involution qProp (Φ dirC symC)
        (pottsCoupledProp_involutive G X v' hv'ne dirC symC)
        (fun σ u ↦ by
          dsimp only [Φ, pottsCoupledProp]
          split_ifs
          · exact optProposalPMF_potts_swapRB G lam hp1 (X v') (Y v') u (σ u)
          · rfl)
    calc
      (pi qProp).map (Prod.snd ∘ fun σ ↦
          (pottsCoinUpdate G X σ dirC symC, pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC))
        = ((pi qProp).map (Φ dirC symC)).map (fun σ ↦ pottsCoinUpdate G Y σ dirC symC) := by
            rw [PMF.map_comp]; rfl
      _ = (pi qProp).map (fun σ ↦ pottsCoinUpdate G Y σ dirC symC) := by rw [hΦ]
  · rw [hXY, Nat.cast_one, mul_one]
    -- Show the uniform bound holds for EVERY fixed `(dirC, symC)`, then average over coins.
    have hfixed : ∀ (dirC : V × V → Bool) (symC : Sym2 V → Bool),
        (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
          (hammingDist (pottsCoinUpdate G X σ dirC symC)
            (pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC) : ℝ)) ≤
          1 - pottsContractionRate α := by
      intro dirC symC
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
      have hprob_some : ∀ (v : V) (c : Fin q), (qProp v (some c)).toReal = (p : ℝ) / (q : ℝ) := by
        intro v c
        rw [optProposalPMF_potts_some G lam hp1 v c, ENNReal.toReal_mul, ENNReal.toReal_div]
        simp [div_eq_mul_inv]
      have hsumExpand :
          (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
            (hammingDist (pottsCoinUpdate G X σ dirC symC)
              (pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC) : ℝ)) =
            ∑ u : V, ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
              (if pottsCoinUpdate G X σ dirC symC u ≠
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u then (1 : ℝ) else 0) := by
        simp_rw [hammingDist_eq_sum_ite, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hsumExpand]
      -- Outside `insert v' (G.neighborFinset v')`, every vertex agrees deterministically.
      have hzero_rest : ∀ u : V, u ≠ v' → u ∉ G.neighborFinset v' →
          (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
            (if pottsCoinUpdate G X σ dirC symC u ≠
              pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u then (1 : ℝ) else 0)) = 0 := by
        intro u hne hnot
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hnotT : ¬ tildeN G dirC v' u := fun h ↦ hnot ((G.mem_neighborFinset v' u).mpr h.1)
        dsimp only [Φ]
        simp [pottsCoupled_eq_outside G heq dirC symC σ hne hnotT]
      have hv'not : v' ∉ G.neighborFinset v' := by simp
      have hsplitV :
          (∑ u : V, ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
            (if pottsCoinUpdate G X σ dirC symC u ≠
              pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u then (1 : ℝ) else 0)) =
            (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
              (if pottsCoinUpdate G X σ dirC symC v' ≠
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC v' then (1 : ℝ) else 0)) +
            ∑ u ∈ G.neighborFinset v', ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
              (if pottsCoinUpdate G X σ dirC symC u ≠
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (insert v' (G.neighborFinset v')))]
        · rw [Finset.sum_insert hv'not]
        · intro u _ hnot
          rw [Finset.mem_insert, not_or] at hnot
          exact hzero_rest u hnot.1 hnot.2
      rw [hsplitV]
      -- Case B bound: each `u ∈ N(v')` contributes `≤ p / q`.
      have hnbr_bound :
          (∑ u ∈ G.neighborFinset v', ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
            (if pottsCoinUpdate G X σ dirC symC u ≠
              pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u then (1 : ℝ) else 0)) ≤
            (G.maxDegree : ℝ) * ((p : ℝ) / (q : ℝ)) := by
        have hterm : ∀ u ∈ G.neighborFinset v',
            (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
              (if pottsCoinUpdate G X σ dirC symC u ≠
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u then (1 : ℝ) else 0)) ≤
              (p : ℝ) / (q : ℝ) := by
          intro u hu
          have hadj : G.Adj v' u := (G.mem_neighborFinset v' u).mp hu
          by_cases hT : tildeN G dirC v' u
          · rcases pottsCoupled_nbr_single_bad_color G hv'ne heq dirC symC hT with ⟨bad, hbad⟩
            calc
              _ ≤ ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
                    (if σ u = some (bad (fun w ↦ σ w.1)) then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum fun σ _ ↦
                    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd (hbad σ h1) h2
                  · norm_num
                  · exact le_rfl
              _ ≤ (p : ℝ) / (q : ℝ) :=
                  expect_pi_cond_eq_le qProp u (fun rest ↦ some (bad rest))
                    (B := (p : ℝ) / (q : ℝ)) (fun rest ↦ (hprob_some u (bad rest)).le)
          · have hzero : ∀ σ, pottsCoinUpdate G X σ dirC symC u =
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC u := fun σ ↦
              pottsCoupled_eq_outside G heq dirC symC σ (G.ne_of_adj hadj).symm hT
            simp only [hzero, ne_eq, not_true_eq_false, ite_false, mul_zero, Finset.sum_const_zero]
            positivity
        calc
          _ ≤ ∑ _u ∈ G.neighborFinset v', ((p : ℝ) / (q : ℝ)) := Finset.sum_le_sum hterm
          _ = ((G.neighborFinset v').card : ℝ) * ((p : ℝ) / (q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (G.maxDegree : ℝ) * ((p : ℝ) / (q : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast G.degree_le_maxDegree v'
      -- Case C bound: `v'` disagrees with prob `≤ 1 - p * ((q - Δ) / q) * (1 - 3 * p / q) ^ Δ`.
      let avail : Finset (Fin q) := Finset.univ.filter fun c ↦ ∀ w ∈ G.neighborFinset v', X w ≠ c
      have havail_card : ((q : ℝ) - (G.maxDegree : ℝ)) ≤ (avail.card : ℝ) := by
        have hsub : Finset.univ \ (G.neighborFinset v').image X ⊆ avail := by
          intro c hc
          rw [Finset.mem_sdiff, Finset.mem_image] at hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun w hw hXw ↦ hc.2 ⟨w, hw, hXw⟩⟩
        have hcard1 : (Finset.univ \ (G.neighborFinset v').image X).card ≤ avail.card :=
          Finset.card_le_card hsub
        have hcard2 : ((G.neighborFinset v').image X).card ≤ (G.neighborFinset v').card :=
          Finset.card_image_le
        have hcard3 : (G.neighborFinset v').card ≤ G.maxDegree := G.degree_le_maxDegree v'
        have hcard4 : q - ((G.neighborFinset v').image X).card ≤
            (Finset.univ \ (G.neighborFinset v').image X).card := by
          have := Finset.le_card_sdiff ((G.neighborFinset v').image X)
            (Finset.univ : Finset (Fin q))
          simpa using this
        have hΔlt : G.maxDegree < q := by
          have : (G.maxDegree : ℝ) < (q : ℝ) := by nlinarith
          exact_mod_cast this
        have hnat : q - G.maxDegree ≤ avail.card := by omega
        have hcast : ((q - G.maxDegree : ℕ) : ℝ) ≤ (avail.card : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hΔlt.le] at hcast
      have hv0_bound :
          (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
            (if pottsCoinUpdate G X σ dirC symC v' ≠
              pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC v' then (1 : ℝ) else 0)) ≤
            1 - (p : ℝ) * (((q : ℝ) - (G.maxDegree : ℝ)) / (q : ℝ)) *
              (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ)) := by
        let Ev (c : Fin q) (σ : V → Option (Fin q)) : Prop :=
          σ v' = some c ∧
            ∀ w ∈ G.neighborFinset v', σ w ≠ some (X v') ∧ σ w ≠ some (Y v') ∧ σ w ≠ some c
        have hgood_sum :
            ∀ σ : V → Option (Fin q),
              (∑ c ∈ avail, if Ev c σ then (1 : ℝ) else 0) +
                (if pottsCoinUpdate G X σ dirC symC v' ≠
                  pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC v' then (1 : ℝ) else 0) ≤ 1 := by
          intro σ
          by_cases hex : ∃ c ∈ avail, Ev c σ
          · rcases hex with ⟨c₀, hc₀, hEv₀⟩
            have huniq : ∀ c ∈ avail, c ≠ c₀ → ¬ Ev c σ := fun c _ hne hEv ↦
              hne (Option.some.inj (hEv.1.symm.trans hEv₀.1))
            have hsum1 : (∑ c ∈ avail, if Ev c σ then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single c₀]
              · simp [hEv₀]
              · intro c hc hne; simp [huniq c hc hne]
              · intro h; exact absurd hc₀ h
            have hagree := pottsCoupled_v0_agree_of_good G heq dirC symC σ hEv₀.1
              (Finset.mem_filter.mp hc₀).2 hEv₀.2
            dsimp only [Φ]
            simp [hsum1, hagree]
          · push Not at hex
            have hsum0 : (∑ c ∈ avail, if Ev c σ then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun c hc ↦ by simp [hex c hc]
            rw [hsum0, zero_add]
            split_ifs <;> norm_num
        have hle_sub :
            (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
              (if pottsCoinUpdate G X σ dirC symC v' ≠
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC v' then (1 : ℝ) else 0)) ≤
            1 - ∑ c ∈ avail, ∑ σ : V → Option (Fin q),
              (pi qProp σ).toReal * (if Ev c σ then (1 : ℝ) else 0) := by
          have hsum1 : ∑ σ : V → Option (Fin q), (pi qProp σ).toReal * (1 : ℝ) = 1 := by
            simp only [mul_one]; exact sum_toReal (pi qProp)
          calc
            (∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
              (if pottsCoinUpdate G X σ dirC symC v' ≠
                pottsCoinUpdate G Y (Φ dirC symC σ) dirC symC v' then (1 : ℝ) else 0))
              ≤ ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
                  ((1 : ℝ) - ∑ c ∈ avail, if Ev c σ then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun σ _ ↦
                  mul_le_mul_of_nonneg_left (by linarith [hgood_sum σ]) ENNReal.toReal_nonneg
            _ = 1 - ∑ c ∈ avail, ∑ σ : V → Option (Fin q),
                  (pi qProp σ).toReal * (if Ev c σ then (1 : ℝ) else 0) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1, Finset.mul_sum]
                congr 1
                exact Finset.sum_comm
        have hEv_ge : ∀ c ∈ avail,
            ((p : ℝ) / (q : ℝ)) * (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ)) ≤
              ∑ σ : V → Option (Fin q), (pi qProp σ).toReal * (if Ev c σ then (1 : ℝ) else 0) := by
          intro c _
          let Pc : V → Option (Fin q) → Prop := fun v a ↦
            if v = v' then a = some c
            else a ≠ some (X v') ∧ a ≠ some (Y v') ∧ a ≠ some c
          have hEv_iff : ∀ σ, Ev c σ ↔ ∀ v ∈ insert v' (G.neighborFinset v'), Pc v (σ v) := by
            intro σ
            constructor
            · intro ⟨h1, h2⟩ v hv
              rcases Finset.mem_insert.mp hv with rfl | hw
              · simp [Pc, h1]
              · have hne : v ≠ v' := (G.ne_of_adj ((G.mem_neighborFinset v' v).mp hw)).symm
                simpa [Pc, hne] using h2 v hw
            · intro hall
              refine ⟨by simpa [Pc] using hall v' (Finset.mem_insert_self v' _), fun w hw ↦ ?_⟩
              have hne : w ≠ v' := (G.ne_of_adj ((G.mem_neighborFinset v' w).mp hw)).symm
              simpa [Pc, hne] using hall w (Finset.mem_insert_of_mem hw)
          have hcongr :
              (∑ σ : V → Option (Fin q), (pi qProp σ).toReal * (if Ev c σ then (1 : ℝ) else 0)) =
                ∑ σ : V → Option (Fin q), (pi qProp σ).toReal *
                  (if ∀ v ∈ insert v' (G.neighborFinset v'), Pc v (σ v) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun σ _ ↦ by simp [hEv_iff σ]
          rw [hcongr, expect_pi_finset_indicator, Finset.prod_insert hv'not]
          have hv'_fac :
              (∑ a : Option (Fin q), (qProp v' a).toReal * (if Pc v' a then (1 : ℝ) else 0)) =
                (p : ℝ) / (q : ℝ) := by
            rw [Finset.sum_eq_single (some c)]
            · simp [Pc, hprob_some v' c]
            · intro a _ hne; simp [Pc, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hv'_fac]
          -- Each neighbor factor is `≥ 1 - 3 * p / q`.
          have hw_ge : ∀ w ∈ G.neighborFinset v',
              1 - 3 * (p : ℝ) / (q : ℝ) ≤
                ∑ a : Option (Fin q), (qProp w a).toReal * (if Pc w a then (1 : ℝ) else 0) := by
            intro w hw
            have hne : w ≠ v' := (G.ne_of_adj ((G.mem_neighborFinset v' w).mp hw)).symm
            have hcomp : ∀ a : Option (Fin q),
                1 - ((if a = some (X v') then (1 : ℝ) else 0) +
                     (if a = some (Y v') then (1 : ℝ) else 0) +
                     (if a = some c then (1 : ℝ) else 0)) ≤
                  if Pc w a then (1 : ℝ) else 0 := by
              intro a
              simp only [Pc, ite_eq_right hne]
              by_cases h1 : a = some (X v') <;> by_cases h2 : a = some (Y v') <;>
                by_cases h3 : a = some c <;> simp [h1, h2, h3] <;> split_ifs <;> norm_num
            have hsum_single : ∀ d : Fin q,
                ∑ a : Option (Fin q), (qProp w a).toReal * (if a = some d then (1 : ℝ) else 0) =
                  (p : ℝ) / (q : ℝ) := by
              intro d
              rw [Finset.sum_eq_single (some d)]
              · simp [hprob_some w d]
              · intro a _ hne'; simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            calc
              1 - 3 * (p : ℝ) / (q : ℝ)
                = ∑ a : Option (Fin q), (qProp w a).toReal *
                    (1 - ((if a = some (X v') then (1 : ℝ) else 0) +
                          (if a = some (Y v') then (1 : ℝ) else 0) +
                          (if a = some c then (1 : ℝ) else 0))) := by
                    simp_rw [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
                      Finset.sum_add_distrib, sum_toReal, hsum_single]
                    ring
              _ ≤ ∑ a : Option (Fin q), (qProp w a).toReal * (if Pc w a then (1 : ℝ) else 0) :=
                    Finset.sum_le_sum fun a _ ↦
                      mul_le_mul_of_nonneg_left (hcomp a) ENNReal.toReal_nonneg
          by_cases hΔ0 : G.maxDegree = 0
          · have hempty : G.neighborFinset v' = ∅ := by
              have hdeg0 : (G.neighborFinset v').card = 0 :=
                Nat.eq_zero_of_le_zero (hΔ0 ▸ G.degree_le_maxDegree v')
              exact Finset.card_eq_zero.mp hdeg0
            simp [hempty, hΔ0]
          · have hΔ1 : 1 ≤ G.maxDegree := Nat.pos_of_ne_zero hΔ0
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
              have hqgt2 : (2 : ℝ) < (q : ℝ) := by
                have hΔ1R : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ1
                nlinarith
              have hqgt2N : 2 < q := by exact_mod_cast hqgt2
              exact_mod_cast (show 3 ≤ q by omega)
            have hx0 : 0 ≤ 3 * (p : ℝ) / (q : ℝ) := by positivity
            have hx1 : 3 * (p : ℝ) / (q : ℝ) ≤ 1 := by
              rw [div_le_one hqpos]; linarith
            have hprod_ge :
                (1 - 3 * (p : ℝ) / (q : ℝ)) ^ (G.neighborFinset v').card ≤
                  ∏ w ∈ G.neighborFinset v',
                    ∑ a : Option (Fin q), (qProp w a).toReal * (if Pc w a then (1 : ℝ) else 0) := by
              rw [← Finset.prod_const]
              revert hw_ge
              refine Finset.induction_on (G.neighborFinset v') (fun _ ↦ le_rfl)
                fun w s hws ih hge ↦ ?_
              rw [Finset.prod_insert hws, Finset.prod_insert hws]
              exact mul_le_mul (hge w (Finset.mem_insert_self w s))
                (ih fun u hu ↦ hge u (Finset.mem_insert_of_mem hu))
                (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr hx1)
                ((sub_nonneg.mpr hx1).trans (hge w (Finset.mem_insert_self w s)))
            have hbern := one_sub_mul_le_one_sub_pow hx1 (G.neighborFinset v').card
            have hdeg : ((G.neighborFinset v').card : ℝ) ≤ (G.maxDegree : ℝ) := by
              exact_mod_cast G.degree_le_maxDegree v'
            have hsub_le :
                1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ) ≤
                  1 - ((G.neighborFinset v').card : ℝ) * (3 * (p : ℝ) / (q : ℝ)) := by
              have hmul : ((G.neighborFinset v').card : ℝ) * (3 * (p : ℝ) / (q : ℝ)) ≤
                  (G.maxDegree : ℝ) * (3 * (p : ℝ) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_right hdeg hx0
              have heq' : (G.maxDegree : ℝ) * (3 * (p : ℝ) / (q : ℝ)) =
                  3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ) := by ring
              linarith
            exact mul_le_mul_of_nonneg_left (hsub_le.trans (hbern.trans hprod_ge)) (by positivity)
        have hsum_avail :
            (p : ℝ) * (((q : ℝ) - (G.maxDegree : ℝ)) / (q : ℝ)) *
                (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ)) ≤
              ∑ c ∈ avail, ∑ σ : V → Option (Fin q),
                (pi qProp σ).toReal * (if Ev c σ then (1 : ℝ) else 0) := by
          have hfac_nonneg : 0 ≤ 1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ) := by
            have h1 : (G.maxDegree : ℝ) / (q : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hqpos (by norm_num)]; nlinarith
            have h2 : 3 * (p : ℝ) * ((G.maxDegree : ℝ) / (q : ℝ)) ≤ 3 / 4 := by
              nlinarith
            have heq' : 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ) =
                3 * (p : ℝ) * ((G.maxDegree : ℝ) / (q : ℝ)) := by ring
            linarith
          calc
            (p : ℝ) * (((q : ℝ) - (G.maxDegree : ℝ)) / (q : ℝ)) *
                (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ))
              = ((q : ℝ) - (G.maxDegree : ℝ)) *
                  (((p : ℝ) / (q : ℝ)) * (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ))) := by
                  ring
            _ ≤ (avail.card : ℝ) *
                  (((p : ℝ) / (q : ℝ)) * (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ))) :=
                  mul_le_mul_of_nonneg_right havail_card (by positivity)
            _ = ∑ _c ∈ avail,
                  (((p : ℝ) / (q : ℝ)) * (1 - 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hEv_ge
        linarith
      -- Final algebraic contraction bound: `≤ 1 - pottsContractionRate α`.
      set r : ℝ := (G.maxDegree : ℝ) / (q : ℝ)
      have hr0 : 0 ≤ r := by positivity
      have hr_lt : r ≤ 1 / α := by
        dsimp only [r]
        rw [div_le_div_iff₀ hqpos (by linarith)]
        linarith
      have h1_sub_r : ((q : ℝ) - (G.maxDegree : ℝ)) / (q : ℝ) = 1 - r := by
        dsimp only [r]; field_simp
      have h3r : 3 * (p : ℝ) * (G.maxDegree : ℝ) / (q : ℝ) = 3 * (p : ℝ) * r := by
        dsimp only [r]; ring
      have hnr : (G.maxDegree : ℝ) * ((p : ℝ) / (q : ℝ)) = (p : ℝ) * r := by
        dsimp only [r]; ring
      rw [h1_sub_r, h3r] at hv0_bound
      rw [hnr] at hnbr_bound
      have halg :
          1 - (p : ℝ) * (1 - r) * (1 - 3 * (p : ℝ) * r) + (p : ℝ) * r ≤
            1 - pottsContractionRate α := by
        unfold pottsContractionRate
        have hstep1 : 3 * (p : ℝ) * r * (1 - r) ≤ (α - 2) / (2 * α) := by
          have hpr : 3 * (p : ℝ) * r ≤ (α - 2) / (2 * α) := by
            calc
              3 * (p : ℝ) * r ≤ 3 * ((α - 2) / 6) * (1 / α) := by
                have h1 := mul_le_mul_of_nonneg_left hp_bound (by norm_num : (0 : ℝ) ≤ 3)
                exact mul_le_mul h1 hr_lt hr0 (by linarith)
              _ = (α - 2) / (2 * α) := by field_simp; ring
          have h1mr : 1 - r ≤ 1 := by linarith
          have h0 : 0 ≤ 3 * (p : ℝ) * r := by positivity
          nlinarith
        have h2r : (α - 2) / α ≤ 1 - 2 * r := by
          have h1 : 2 * r ≤ 2 / α := by
            have hmul := mul_le_mul_of_nonneg_left hr_lt (by norm_num : (0 : ℝ) ≤ 2)
            have hring : 2 * (1 / α) = 2 / α := by ring
            linarith
          have h2 : 1 - 2 / α = (α - 2) / α := by field_simp
          linarith
        have hinner : (α - 2) / (2 * α) ≤ (1 - r) * (1 - 3 * (p : ℝ) * r) - r := by
          have : (1 - r) * (1 - 3 * (p : ℝ) * r) - r = 1 - 2 * r - 3 * (p : ℝ) * r * (1 - r) := by
            ring
          have hhalf : (α - 2) / α - (α - 2) / (2 * α) = (α - 2) / (2 * α) := by
            field_simp; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hinner hp_pos.le
        have hrhs : (p : ℝ) * ((α - 2) / (2 * α)) = (p : ℝ) * (α - 2) / (2 * α) := by ring
        linarith
      linarith
    -- Average `hfixed` over `(dirC, symC)`.
    simp only [ω, sum_bind_mul, sum_map_mul]
    refine sum_mul_le _ _ _ fun dirC ↦ ?_
    exact sum_mul_le _ _ _ fun symC ↦ hfixed dirC symC

/-- **Potts Fast Mixing Theorem (`mixingpotts`, Section 3.1, line 226 & Appendix A)**:
Fix any constant `α > 2`. On any finite nonempty graph `G` with `q > α * Δ` colors and any edge
parameter `0 ≤ λ ≤ 1` (covering all inverse temperatures `β ≥ 0` via `λ = exp(-β)` and proper
`q`-colorings `β = ∞` via `λ = 0`), the Distributed Metropolis-Hastings Markov chain `pottsMH`
with constant activation probability `p = pottsActivationProb α` satisfies
`t_mix(δ) ≤ ⌈(log |V| - log δ) / pottsContractionRate α⌉`. -/
theorem pottsMixing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} [NeZero q] {α : ℝ} (hα : 2 < α)
    (hq : α * (G.maxDegree : ℝ) < (q : ℝ)) {lam : ℝ≥0} (hlam : lam ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let hΔlt : G.maxDegree < q := by
      have : (G.maxDegree : ℝ) < (q : ℝ) := by nlinarith
      exact_mod_cast this
    (pottsMH G q lam (pottsActivationProb α)).mixingTime
      ((pottsMRF G q lam).pmf (pottsMRF_partitionFunction_pos_of_lt_q G hΔlt lam)) δ ≤
        (⌈(Real.log (Fintype.card V : ℝ) - Real.log δ) / pottsContractionRate α⌉₊ : ℕ) := by
  intro hΔlt
  let p := pottsActivationProb α
  have hp1 : p ≤ 1 := pottsActivationProb_le_one hα
  have hZ := pottsMRF_partitionFunction_pos_of_lt_q G hΔlt lam
  have hstat : (pottsMH G q lam p).IsStationary ((pottsMRF G q lam).pmf hZ) :=
    isStationary_pottsMH G q lam hp1 hZ
  by_cases hq2 : 2 ≤ q
  · have hrate_pos : 0 < pottsContractionRate α := pottsContractionRate_pos hα
    have hrate_half : pottsContractionRate α ≤ 1 / 2 := pottsContractionRate_le_half hα
    have hκ0 : 0 ≤ 1 - pottsContractionRate α := by linarith
    have hκexp : 1 - pottsContractionRate α ≤ Real.exp (-pottsContractionRate α) := by
      linarith [Real.add_one_le_exp (-pottsContractionRate α)]
    have hcardPos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := V)
    exact hstat.mixingTime_le_of_pathCoupling isPathMetric_hammingDist hκ0 hrate_pos hκexp
      (fun X Y hXY ↦ exists_coupling_pottsMH G hq2 hα hq hlam hXY)
      hcardPos
      (fun X Y ↦ by exact_mod_cast hammingDist_le_card_fintype (x := X) (y := Y))
      hδ
  · -- Degenerate case `q = 1` (possible only when `Δ = 0`): state space is a subsingleton.
    have hq1 : q = 1 := by have := NeZero.pos q; omega
    subst hq1
    refine mixingTime_le_of_distToStationary_le ?_
    refine distToStationary_le _ _ (fun X ↦ ?_) hδ.le
    have hpmfEq : ((pottsMH G 1 lam p ^
        ⌈(Real.log (Fintype.card V : ℝ) - Real.log δ) / pottsContractionRate α⌉₊) X) =
        (pottsMRF G 1 lam).pmf hZ := by
      ext Y
      have h1 := ((pottsMH G 1 lam p ^
        ⌈(Real.log (Fintype.card V : ℝ) - Real.log δ) / pottsContractionRate α⌉₊) X).tsum_coe
      have h2 := ((pottsMRF G 1 lam).pmf hZ).tsum_coe
      rw [tsum_fintype, Finset.sum_eq_single Y
        (fun Z _ hne ↦ absurd (Subsingleton.elim Z Y) hne)
        (fun h ↦ absurd (Finset.mem_univ Y) h)] at h1 h2
      exact h1.trans h2.symm
    rw [hpmfEq, dist_self]
    exact hδ.le

/-- Corollary of `pottsMixing` stated directly for `(pottsModel G q).gibbsPMF β` at every
inverse temperature `β ≥ 0`. -/
theorem pottsMixing_gibbs {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} [NeZero q] {α β : ℝ} (hα : 2 < α) (hβ : 0 ≤ β)
    (hq : α * (G.maxDegree : ℝ) < (q : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (pottsMH G q (Real.toNNReal (Real.exp (-β))) (pottsActivationProb α)).mixingTime
      ((pottsModel G q).gibbsPMF β) δ ≤
        (⌈(Real.log (Fintype.card V : ℝ) - Real.log δ) / pottsContractionRate α⌉₊ : ℕ) := by
  have hΔlt : G.maxDegree < q := by
    have : (G.maxDegree : ℝ) < (q : ℝ) := by nlinarith
    exact_mod_cast this
  have hlam : Real.toNNReal (Real.exp (-β)) ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, NNReal.coe_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hrep := pottsMRF_representsGibbs G q β
  have hlam_eq : Real.toNNReal (Real.exp (-β)) = NNReal.mk (Real.exp (-β)) (Real.exp_pos _).le := by
    ext; exact Real.coe_toNNReal _ (Real.exp_pos _).le
  have hpmf : (pottsMRF G q (Real.toNNReal (Real.exp (-β)))).pmf
      (pottsMRF_partitionFunction_pos_of_lt_q G hΔlt _) = (pottsModel G q).gibbsPMF β := by
    rw [← hrep.pmf_eq]
    congr 1
    rw [hlam_eq]
  rw [← hpmf]
  exact pottsMixing G hα hq hlam hδ

end PottsMixing

end Papers.arxiv_2508_13083

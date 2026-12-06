module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_26410.Defs
import Papers.arxiv_2510_26410.InverseCliqueBounds
import Papers.arxiv_2510_26410.MainSpectralTuran
import Papers.arxiv_2510_26410.TechnicalLemmas

/-!
# Classical Spectral Graph Inequalities (`arXiv:2510.26410`)

Formalization of the classical spectral inequalities of Stanley (Corollary 2.3) and Hong
(Corollary 2.4) derived as consequences of the localized spectral Turán framework in Liu and
Ning, *A new spectral Turán theorem for weighted graphs and consequences* (`arXiv:2510.26410`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2510_26410.coro_stanley` (`coro:Stanley`):
  Stanley's inequality `G.adjSpectralRadius ≤ -1 / 2 + √(2 * m + 1 / 4)`.
- `Papers.arxiv_2510_26410.hasNoIsolatedVertices_iff_forall_one_le_degree`:
  equivalence between `G.HasNoIsolatedVertices` and `∀ v, 1 ≤ G.degree v`.
- `Papers.arxiv_2510_26410.coro_hong` (`coro:Hong`):
  Hong's inequality `G.adjSpectralRadius ≤ √(2 * m - n + 1)` under `∀ v, 1 ≤ G.degree v`.
- `Papers.arxiv_2510_26410.coro_hong_of_hasNoIsolatedVertices`:
  Hong's inequality phrased in terms of `G.HasNoIsolatedVertices`.

## Source correspondence

Corresponds to Corollary 2.3 (`coro:Stanley`) and Corollary 2.4 (`coro:Hong`) in Section 2 and
Section 4 of `arXiv:2510.26410`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix

/-! ### 1. Combinatorial and Induced-Subgraph Helpers -/

section Helpers

private lemma adjSpectralRadius_sq_le_sum_degree_mul_vertexCliqueFactor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ^ 2 ≤ ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v := by
  have hle := coro_liu_ning_26_le G
  have hnn_sum : 0 ≤ 2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e he ↦ ?_)
    induction e using Sym2.ind with
    | _ u v => exact edgeCliqueFactor_nonneg (G.mem_edgeFinset.mp he)
  have hsq : G.adjSpectralRadius ^ 2 ≤ 2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e := by
    have hpow := pow_le_pow_left₀ G.adjSpectralRadius_nonneg hle 2
    rwa [Real.sq_sqrt hnn_sum] at hpow
  have hedge :
      2 * ∑ e ∈ G.edgeFinset, edgeCliqueFactor G e ≤
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ vertexCliqueFactor G u + vertexCliqueFactor G v,
            fun _ _ ↦ add_comm _ _⟩ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have h1 : edgeCliqueFactor G s(u, v) ≤ vertexCliqueFactor G u :=
        edgeCliqueFactor_le_vertexCliqueFactor hadj
      have h2 : edgeCliqueFactor G s(u, v) ≤ vertexCliqueFactor G v := by
        rw [Sym2.eq_swap]
        exact edgeCliqueFactor_le_vertexCliqueFactor hadj.symm
      simp only [Sym2.lift_mk]
      linarith
  have hsum_eq := sum_edgeFinset_lift_add G (vertexCliqueFactor G)
  linarith

private lemma isCompClosed_reachable {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    G.IsCompClosed {u : V | G.Reachable v₀ u} := by
  rw [SimpleGraph.isCompClosed_iff]
  intro u w hu hadj
  exact hu.trans hadj.reachable

private lemma connected_induce_reachable {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (G.induce {u : V | G.Reachable v₀ u}).Connected := by
  let S : Set V := {u : V | G.Reachable v₀ u}
  let H : SimpleGraph S := G.induce S
  have hS : G.IsCompClosed S := isCompClosed_reachable G v₀
  have hreach : ∀ {a b : V} (ha : a ∈ S) (p : G.Walk a b),
      ∃ hb : b ∈ S, H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha p
    induction p with
    | nil => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a c b hadj q ih =>
      have hc : c ∈ S := hS ha hadj
      obtain ⟨hb, hcb⟩ := ih hc
      exact ⟨hb, (SimpleGraph.Adj.reachable (show H.Adj ⟨a, ha⟩ ⟨c, hc⟩ from hadj)).trans hcb⟩
  exact {
    preconnected := fun u w ↦ by
      obtain ⟨p⟩ : G.Reachable u.1 w.1 := u.2.symm.trans w.2
      exact (hreach u.2 p).2
    nonempty := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩ }

private lemma adjSpectralRadius_le_induce_of_eigenvector {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V → ℝ}
    (heig : G.adjMatrix ℝ *ᵥ v = G.adjSpectralRadius • v) {v₀ : V} (hv₀ : v v₀ ≠ 0)
    [DecidablePred (· ∈ {u : V | G.Reachable v₀ u})]
    [DecidableRel (G.induce {u : V | G.Reachable v₀ u}).Adj] :
    G.adjSpectralRadius ≤ (G.induce {u : V | G.Reachable v₀ u}).adjSpectralRadius := by
  let S : Set V := {u : V | G.Reachable v₀ u}
  let H : SimpleGraph S := G.induce S
  have hS : G.IsCompClosed S := isCompClosed_reachable G v₀
  let y : S → ℝ := fun u ↦ v u.1
  have hy_ne : y ≠ 0 := by
    refine Function.ne_iff.mpr ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩, ?_⟩
    exact hv₀
  have hy_eig : H.adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y := by
    ext u
    have hu_eq := congrFun heig u.1
    rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul] at hu_eq ⊢
    simp only [dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul] at hu_eq ⊢
    have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ S)
      (fun w ↦ if G.Adj u.1 w then v w else 0)
    have hcompl_zero :
        ∑ w : {w : V // ¬ w ∈ S}, (if G.Adj u.1 w.1 then v w.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hnot : ¬ G.Adj u.1 w.1 := fun hadj ↦ w.2 (hS u.2 hadj)
      simp [hnot]
    have hsub : ∑ w : S, (if H.Adj u w then y w else 0) =
        ∑ w : S, (if G.Adj u.1 w.1 then v w.1 else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact if_congr Iff.rfl rfl rfl
    rw [hsub]
    have hsum_eq : ∑ w : S, (if G.Adj u.1 w.1 then v w.1 else 0) =
        ∑ w : V, (if G.Adj u.1 w then v w else 0) := by
      linarith [hsplit, hcompl_zero]
    rw [hsum_eq, hu_eq]
  rw [SimpleGraph.adjSpectralRadius_def]
  exact (le_abs_self G.adjSpectralRadius).trans
    (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hy_ne hy_eig)

private lemma two_mul_card_edgeFinset_induce_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)] (hS : G.IsCompClosed S)
    [DecidableRel (G.induce S).Adj] (hδ : ∀ v : V, 1 ≤ G.degree v) :
    2 * #(G.induce S).edgeFinset + Fintype.card {v : V // ¬ v ∈ S} ≤ 2 * #G.edgeFinset := by
  have hdeg_eq : ∀ u : S, (G.induce S).degree u = G.degree u.1 := fun u ↦ by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · rw [SimpleGraph.mem_neighborFinset] at hz
      exact ⟨⟨z, hS u.2 hz⟩,
        ((G.induce S).mem_neighborFinset u ⟨z, hS u.2 hz⟩).mpr hz, rfl⟩
  have hH_edges : 2 * #(G.induce S).edgeFinset = ∑ u : S, G.degree u.1 := by
    rw [← (G.induce S).sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun u _ ↦ hdeg_eq u
  have hG_edges :
      2 * #G.edgeFinset = (∑ u : S, G.degree u.1) + ∑ u : {v : V // ¬ v ∈ S}, G.degree u.1 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun v : V ↦ G.degree v)).symm
  have hcompl_ge : Fintype.card {v : V // ¬ v ∈ S} ≤ ∑ u : {v : V // ¬ v ∈ S}, G.degree u.1 := by
    calc
      Fintype.card {v : V // ¬ v ∈ S} = ∑ _ : {v : V // ¬ v ∈ S}, 1 := by simp
      _ ≤ ∑ u : {v : V // ¬ v ∈ S}, G.degree u.1 :=
        Finset.sum_le_sum fun u _ ↦ hδ u.1
  omega

end Helpers

/-! ### 2. Stanley's Spectral Inequality (`coro:Stanley`) -/

section Stanley

/-- **Stanley's spectral inequality (`coro:Stanley`)**: for any finite simple graph `G` with
`m = #G.edgeFinset` edges, `G.adjSpectralRadius ≤ -1 / 2 + √(2 * m + 1 / 4)`. -/
theorem coro_stanley {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ -1 / 2 + Real.sqrt (2 * (#G.edgeFinset : ℝ) + 1 / 4) := by
  let Sinv : ℝ := ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1)
  let T : ℝ := (Fintype.card V : ℝ) - Sinv
  have hsum_deg_cast : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    have hnat : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
    have hreal : ((∑ v : V, G.degree v : ℕ) : ℝ) = ((2 * #G.edgeFinset : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hreal
  have hsum_frac : ∑ v : V, (G.degree v : ℝ) / ((G.degree v : ℝ) + 1) = T := by
    have hterm : ∀ v : V,
        (G.degree v : ℝ) / ((G.degree v : ℝ) + 1) = 1 - (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
      intro v
      have hpos : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
      ring
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hrad_sq : G.adjSpectralRadius ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) - T := by
    have h1 := adjSpectralRadius_sq_le_sum_degree_mul_vertexCliqueFactor G
    have hterm_le : ∀ v : V,
        (G.degree v : ℝ) * vertexCliqueFactor G v ≤
          (G.degree v : ℝ) - (G.degree v : ℝ) / ((G.degree v : ℝ) + 1) := by
      intro v
      have hcl_pos : (0 : ℝ) < G.vertexCliqueNum v :=
        Nat.cast_pos.mpr (G.one_le_vertexCliqueNum v)
      have hcl_le : (G.vertexCliqueNum v : ℝ) ≤ (G.degree v : ℝ) + 1 := by
        exact_mod_cast G.vertexCliqueNum_le_degree_add_one v
      have heq :
          (G.degree v : ℝ) * vertexCliqueFactor G v =
            (G.degree v : ℝ) - (G.degree v : ℝ) / (G.vertexCliqueNum v : ℝ) := by
        rw [vertexCliqueFactor_def]
        field_simp [hcl_pos.ne']
      have hdiv :
          (G.degree v : ℝ) / ((G.degree v : ℝ) + 1) ≤
            (G.degree v : ℝ) / (G.vertexCliqueNum v : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcl_pos hcl_le
      linarith
    have hsum_le :
        ∑ v : V, (G.degree v : ℝ) * vertexCliqueFactor G v ≤
          ∑ v : V, ((G.degree v : ℝ) - (G.degree v : ℝ) / ((G.degree v : ℝ) + 1)) :=
      Finset.sum_le_sum fun v _ ↦ hterm_le v
    rw [Finset.sum_sub_distrib, hsum_deg_cast, hsum_frac] at hsum_le
    exact h1.trans hsum_le
  have hT_nonneg : 0 ≤ T := by
    have hinv_le : Sinv ≤ (Fintype.card V : ℝ) := by
      calc
        Sinv ≤ ∑ _ : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have h1 : (1 : ℝ) ≤ (G.degree v : ℝ) + 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
          exact div_le_one_of_le₀ h1 (by positivity)
        _ = (Fintype.card V : ℝ) := by simp
    linarith
  have hmain : 2 * (#G.edgeFinset : ℝ) ≤ T * (T + 1) := by
    have h0 := lemma_main G
    have hT1 : (Fintype.card V : ℝ) + 1 - ∑ v : V, (1 : ℝ) / ((G.degree v : ℝ) + 1) = T + 1 := by
      dsimp only [T, Sinv]
      ring
    rwa [hT1] at h0
  let R : ℝ := Real.sqrt (2 * (#G.edgeFinset : ℝ) + 1 / 4)
  have hR_le : R ≤ T + 1 / 2 := by
    have hsq : 2 * (#G.edgeFinset : ℝ) + 1 / 4 ≤ (T + 1 / 2) ^ 2 := by linarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  have hR_sq : R ^ 2 = 2 * (#G.edgeFinset : ℝ) + 1 / 4 := Real.sq_sqrt (by positivity)
  have hrad_le_sq : G.adjSpectralRadius ^ 2 ≤ (-1 / 2 + R) ^ 2 := by
    have hid : (-1 / 2 + R) ^ 2 = 2 * (#G.edgeFinset : ℝ) + 1 / 2 - R := by
      linarith [hR_sq, show (-1 / 2 + R) ^ 2 = 1 / 4 - R + R ^ 2 by ring]
    linarith
  have hle_sqrt := Real.le_sqrt_of_sq_le hrad_le_sq
  have hrhs_nonneg : 0 ≤ -1 / 2 + R := by
    have hquarter : (1 / 2 : ℝ) ≤ R := by
      have h14 : (1 / 4 : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) + 1 / 4 := by
        linarith [Nat.cast_nonneg (α := ℝ) (#G.edgeFinset)]
      calc
        (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt (1 / 4) := by norm_num
        _ ≤ R := Real.sqrt_le_sqrt h14
    linarith
  rwa [Real.sqrt_sq hrhs_nonneg] at hle_sqrt

end Stanley

/-! ### 3. Hong's Spectral Inequality (`coro:Hong`) -/

section Hong

/-- A finite simple graph has no isolated vertices if and only if its minimum degree is at least
`1` (`∀ v, 1 ≤ G.degree v`). -/
theorem hasNoIsolatedVertices_iff_forall_one_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.HasNoIsolatedVertices ↔ ∀ v : V, 1 ≤ G.degree v := by
  rw [SimpleGraph.hasNoIsolatedVertices_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← G.degree_pos_iff_exists_adj v, Nat.succ_le_iff]

/-- **Hong's spectral inequality (`coro:Hong`)**: for any finite simple graph `G` on `n` vertices
and `m` edges with minimum degree `δ(G) ≥ 1`, `G.adjSpectralRadius ≤ √(2 * m - n + 1)`. -/
theorem coro_hong {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v : V, 1 ≤ G.degree v) :
    G.adjSpectralRadius ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 1) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.adjSpectralRadius_isEmpty]
    exact Real.sqrt_nonneg _
  · obtain ⟨v, _, hv_unit, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero] at hv_unit
      norm_num at hv_unit
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hv_ne
    let S : Set V := {u : V | G.Reachable v₀ u}
    let H : SimpleGraph S := G.induce S
    have hS : G.IsCompClosed S := isCompClosed_reachable G v₀
    have hH_conn : H.Connected := connected_induce_reachable G v₀
    have hrad_le : G.adjSpectralRadius ≤ H.adjSpectralRadius :=
      adjSpectralRadius_le_induce_of_eigenvector G heig hv₀
    have hrad_sq :
        H.adjSpectralRadius ^ 2 ≤
          2 * (#H.edgeFinset : ℝ) - (Fintype.card S : ℝ) + 1 := by
      have hln := coro_liu_ning_26_le H
      have hnn_sum : 0 ≤ 2 * ∑ e ∈ H.edgeFinset, edgeCliqueFactor H e := by
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun e he ↦ ?_)
        induction e using Sym2.ind with
        | _ u w => exact edgeCliqueFactor_nonneg (H.mem_edgeFinset.mp he)
      have hsq : H.adjSpectralRadius ^ 2 ≤ 2 * ∑ e ∈ H.edgeFinset, edgeCliqueFactor H e := by
        have hpow := pow_le_pow_left₀ H.adjSpectralRadius_nonneg hln 2
        rwa [Real.sq_sqrt hnn_sum] at hpow
      have hsum_fac :
          ∑ e ∈ H.edgeFinset, edgeCliqueFactor H e =
            (#H.edgeFinset : ℝ) - ∑ e ∈ H.edgeFinset, 1 / (H.edgeCliqueNum e : ℝ) := by
        have hcongr : ∀ e ∈ H.edgeFinset,
            edgeCliqueFactor H e = 1 - 1 / (H.edgeCliqueNum e : ℝ) := fun e he ↦ by
          have h2 : 2 ≤ H.edgeCliqueNum e := H.two_le_edgeCliqueNum_of_mem_edgeFinset he
          exact edgeCliqueFactor_eq_one_sub_inv (by omega)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hlb := thm_lowerbound_ce_connected hH_conn
      linarith
    have hG_sq : G.adjSpectralRadius ^ 2 ≤ H.adjSpectralRadius ^ 2 :=
      pow_le_pow_left₀ G.adjSpectralRadius_nonneg hrad_le 2
    have hedge_nat := two_mul_card_edgeFinset_induce_add G hS hδ
    have hedge_real :
        2 * (#H.edgeFinset : ℝ) + (Fintype.card {v : V // ¬ v ∈ S} : ℝ) ≤
          2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast hedge_nat
    have hcard_split :
        (Fintype.card S : ℝ) + (Fintype.card {v : V // ¬ v ∈ S} : ℝ) =
          (Fintype.card V : ℝ) := by
      have hnat : Fintype.card S + Fintype.card {v : V // ¬ v ∈ S} = Fintype.card V := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.sumCompl (· ∈ S))
      exact_mod_cast hnat
    have hbound_sq :
        G.adjSpectralRadius ^ 2 ≤
          2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 1 := by
      linarith
    exact Real.le_sqrt_of_sq_le hbound_sq

/-- **Hong's spectral inequality (`coro:Hong`, isolated-vertex-free form)**: for any finite simple
graph `G` on `n` vertices and `m` edges with no isolated vertices,
`G.adjSpectralRadius ≤ √(2 * m - n + 1)`. -/
theorem coro_hong_of_hasNoIsolatedVertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnoiso : G.HasNoIsolatedVertices) :
    G.adjSpectralRadius ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) + 1) :=
  coro_hong G ((hasNoIsolatedVertices_iff_forall_one_le_degree G).mp hnoiso)

end Hong

end Papers.arxiv_2510_26410

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Spectra of Double Stars and Non-DS Double Star Families

This module formalizes the introductory spectral invariants and the non-DS constructions for double
stars $P_2(a, b)$ (`SimpleGraph.doubleStar a b`) from Emily Barranca and Michael D. Barrus,
*"A characterization of all graphs cospectral to the double star $P_2(1,n)$"*
(`arXiv:2506.06934v1`), under standard Lean axioms:
1. Introductory witnesses ($K_{1,4}$ vs $C_4 + K_1$), bipartite spectral symmetry, bridge-join
   isomorphism and diameter of $P_2(a, b)$, star DS characterization $P_2(0, n) \cong K_{1, n+1}$,
   and small DS double stars $P_2(1, 0)$, $P_2(1, 1)$, $P_2(1, 2)$, $P_2(2, 1)$.
2. Bridge recurrence, closed-form characteristic polynomial, explicit eigenvalues `doubleStarEig1`
   and `doubleStarEig2`, and real spectrum multiset of $P_2(a, b)$.
3. Five-block rank-$2$ bipartite graph `fiveBlockGraph`, Schur complement characteristic polynomial,
   all eight non-DS families, and boundary DS counterexamples at small parameters.
4. Even double stars $P_2(1, 2k)$ and graphs `graphA a`, `graphB a`, connectedness, cospectrality,
   coincidence $A_2 \cong B_1$, and two non-isomorphic cospectral mates for even $k > 2$.

## Main declarations

- `Papers.arxiv_2506_06934.isBipartite_iff_eigenvalueMultiplicity_neg`,
  `Papers.arxiv_2506_06934.doubleStarIsoBridgeJoin`,
  `Papers.arxiv_2506_06934.diam_doubleStar_eq_three`
- `Papers.arxiv_2506_06934.doubleStarZeroIsoCompleteBipartite`,
  `Papers.arxiv_2506_06934.isDeterminedBySpectrum_doubleStar_zero_iff`,
  `Papers.arxiv_2506_06934.isDeterminedBySpectrum_doubleStar_one_one`,
  `Papers.arxiv_2506_06934.isDeterminedBySpectrum_doubleStar_one_two`
- `Papers.arxiv_2506_06934.charpoly_doubleStar`, `Papers.arxiv_2506_06934.doubleStarEig1`,
  `Papers.arxiv_2506_06934.doubleStarEig2`,
  `Papers.arxiv_2506_06934.spectrumMultiset_doubleStar`
- `Papers.arxiv_2506_06934.fiveBlockGraph`,
  `Papers.arxiv_2506_06934.charpoly_fiveBlockGraph_int`
- `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_two_odd`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_three_even`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_four`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_eight`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_nine`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one_right`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_two_mul_succ`
- `Papers.arxiv_2506_06934.graphA`, `Papers.arxiv_2506_06934.graphB`,
  `Papers.arxiv_2506_06934.charpoly_graphA`, `Papers.arxiv_2506_06934.charpoly_graphB`,
  `Papers.arxiv_2506_06934.not_isDeterminedBySpectrum_doubleStar_one_even`,
  `Papers.arxiv_2506_06934.graphATwoIsoGraphBOne`,
  `Papers.arxiv_2506_06934.exists_two_mates_doubleStar_one_even_of_two_lt`

## Source correspondence

- `\label{sec: intro}` (Section 1): `spectrumMultiset_completeBipartiteGraph_one_four`,
  `spectrumMultiset_cycleGraph_four_sum_bot`, `connected_completeBipartiteGraph_one_four`,
  `isTree_completeBipartiteGraph_one_four`, `not_connected_cycleGraph_four_sum_bot`,
  `not_isAcyclic_cycleGraph_four_sum_bot`, `isBipartite_iff_eigenvalueMultiplicity_neg`,
  `isBipartite_iff_spectrumMultiset_map_neg`, `doubleStarIsoBridgeJoin`,
  `diam_doubleStar_le_three`, `diam_doubleStar_eq_three`, `doubleStarZeroIsoCompleteBipartite`,
  `spectrumMultiset_doubleStar_zero`, `areCospectral_doubleStar_zero_completeBipartite_sum_bot`,
  `isEmpty_iso_doubleStar_zero_completeBipartite_sum_bot`,
  `isDeterminedBySpectrum_doubleStar_zero_iff_of_one_le`,
  `isDeterminedBySpectrum_doubleStar_zero_iff`, `isDeterminedBySpectrum_doubleStar_one_zero`,
  `isDeterminedBySpectrum_doubleStar_one_one`, `isDeterminedBySpectrum_doubleStar_one_two`,
  `isDeterminedBySpectrum_doubleStar_two_one`.
- `\label{double_star_spec}` (Theorem 2.1): `charpoly_doubleStar_eq_bridge`, `charpoly_doubleStar`,
  `charpoly_doubleStar_factored`, `doubleStarEig1`, `doubleStarEig2`, `spectrumMultiset_doubleStar`,
  `spectrumMultiset_doubleStar_of_pos`, `doubleStarEig2_pos`, `doubleStarEig2_lt_doubleStarEig1`.
- `\label{thm:pairs}` (Theorem 2.3): `fiveBlockGraph`, `charpoly_fiveBlockGraph_int`,
  `not_isDeterminedBySpectrum_doubleStar_two_odd`, `counterexample_thm23_i`,
  `not_isDeterminedBySpectrum_doubleStar_three_even`, `not_isDeterminedBySpectrum_doubleStar_four`,
  `not_isDeterminedBySpectrum_doubleStar_eight`, `not_isDeterminedBySpectrum_doubleStar_nine`,
  `not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one`, `counterexample_thm23_vi`,
  `not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one_right`, `counterexample_thm23_vii`,
  `not_isDeterminedBySpectrum_doubleStar_two_mul_succ`.
- `\label{thm: P_2(1,even)}` & `\label{fig: Aa Ba}` (Theorem 2.4 & Figure 2.1): `graphA`, `graphB`,
  `graphAIsoFiveBlock`, `graphBIsoFiveBlock`, `charpoly_graphA`, `charpoly_graphB`,
  `not_isIsolated_graphA`, `connected_graphA`, `not_isIsolated_graphB`, `connected_graphB`,
  `areCospectral_doubleStar_one_even_graphA_sum_bot`,
  `not_isDeterminedBySpectrum_doubleStar_one_even`,
  `areCospectral_doubleStar_one_four_mul_graphB_sum_bot`, `graphATwoIsoGraphBOne`,
  `graphATwoSumBotIsoGraphBOneSumBot`, `exists_two_mates_doubleStar_one_even_of_two_lt`.

## Formalization Notes

- For $P_2(0, n) \cong K_{1, n+1}$, at $n = 0$ one has $P_2(0, 0) \cong K_2$,
  which is DS even though $0 + 1 = 1$ is not prime; both the $n \ge 1$ equivalence and the
  unconditional $n = 0 \lor \mathrm{Prime}(n + 1)$ characterization are formalized.
- In `\label{thm:pairs}`: (i) requires $b \ge 3$ (`counterexample_thm23_i`: $P_2(2, 1)$ is DS);
  (vi) requires $n \ge 2$ (`counterexample_thm23_vi`: $P_2(1, 1)$ is DS); (vii) requires $r \ge 2$
  (`counterexample_thm23_vii`: $P_2(2, 0)$ is DS).
- In `\label{thm: P_2(1,even)}`: when $k = 2$, $A_2 + K_1 \cong B_1 + K_1$
  (`graphATwoSumBotIsoGraphBOneSumBot`); two non-isomorphic mates exist for all even $k > 2$.
-/

@[expose] public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial

/-! ### Private Algebraic and Spectral Helpers -/

private lemma map_adjMatrix_ringHom_aux {V R S : Type*} [Semiring R] [Semiring S]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S) :
    (G.adjMatrix R).map f = G.adjMatrix S := by
  ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
private lemma charpoly_adjMatrix_int_map {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom R) = (G.adjMatrix R).charpoly := by
  rw [← Matrix.charpoly_map, map_adjMatrix_ringHom_aux]
private lemma trace_adjMatrix_pow_nat_to_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (((G.adjMatrix ℕ) ^ k).trace : ℝ) = ((G.adjMatrix ℝ) ^ k).trace := by
  have hpow : ((G.adjMatrix ℕ) ^ k).map (Nat.castRingHom ℝ) = (G.adjMatrix ℝ) ^ k := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, map_adjMatrix_ringHom_aux]
  simp only [Matrix.trace, Matrix.diag_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by simpa using congrArg (fun M : Matrix V V ℝ ↦ M u u) hpow
private lemma eval_charpoly_eq_det_sub_aux {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (y : R) : M.charpoly.eval y = (y • (1 : Matrix V V R) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; ext u v
  by_cases huv : u = v <;> [subst huv; skip] <;>
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, *]
private lemma charpoly_bot_fin (k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (⊥ : SimpleGraph (Fin k)).Adj] :
    ((⊥ : SimpleGraph (Fin k)).adjMatrix R).charpoly = Polynomial.X ^ k := by
  have h0 : (⊥ : SimpleGraph (Fin k)).adjMatrix R = 0 := by ext i j; simp [adjMatrix_apply]
  rw [h0, Matrix.charpoly_zero, Fintype.card_fin]
private lemma roots_X_pow_real (k : ℕ) :
    ((Polynomial.X : ℝ[X]) ^ k).roots = Multiset.replicate k 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      (pow_ne_zero m Polynomial.X_ne_zero)), Polynomial.roots_X, ih, Multiset.replicate_succ,
      Multiset.singleton_add]
private lemma roots_quadratic_sq_real {r : ℝ} :
    ((Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (r ^ 2)).roots = {r, -r} := by
  have hfac : (Polynomial.X : ℝ[X]) ^ 2 - Polynomial.C (r ^ 2) =
      (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (-r)) := by
    rw [map_pow, map_neg]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r)
    (Polynomial.X_sub_C_ne_zero (-r))), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
private lemma roots_biquadratic_real {r₁ r₂ B C₀ : ℝ} (hsum : r₁ ^ 2 + r₂ ^ 2 = B)
    (hprod : r₁ ^ 2 * r₂ ^ 2 = C₀) :
    ((Polynomial.X : ℝ[X]) ^ 4 - Polynomial.C B * Polynomial.X ^ 2 + Polynomial.C C₀).roots =
      {r₁, r₂, -r₂, -r₁} := by
  have hfac : (Polynomial.X : ℝ[X]) ^ 4 - Polynomial.C B * Polynomial.X ^ 2 + Polynomial.C C₀ =
      ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) *
        ((Polynomial.X - Polynomial.C (-r₂)) * (Polynomial.X - Polynomial.C (-r₁))) := by
    rw [← hsum, ← hprod, map_add, map_mul, map_pow, map_pow, map_neg, map_neg]; ring
  have h1 := mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  have h2 := mul_ne_zero (Polynomial.X_sub_C_ne_zero (-r₂)) (Polynomial.X_sub_C_ne_zero (-r₁))
  rw [hfac, Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_mul h1,
    Polynomial.roots_mul h2, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
private lemma adjEigenvalues_le_of_embedding {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {P : SimpleGraph U} {G : SimpleGraph V}
    [DecidableRel P.Adj] [DecidableRel G.Adj] (f : P ↪g G) (i : Fin (Fintype.card U)) :
    P.adjEigenvalues i ≤
      G.adjEigenvalues (Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) i) := by
  have hsub : (G.adjMatrix ℝ).submatrix f.toEmbedding f.toEmbedding = P.adjMatrix ℝ := by
    ext a b; simp [Matrix.submatrix_apply, adjMatrix_apply, f.map_adj_iff]
  have heq : (G.isHermitian_adjMatrix_real.submatrix f.toEmbedding).eigenvalues₀ =
      P.adjEigenvalues := by rw [adjEigenvalues_def]; congr 1
  rw [← heq, adjEigenvalues_def]
  exact G.isHermitian_adjMatrix_real.eigenvalues₀_submatrix_le f.toEmbedding i
private lemma adjEigenvalues_one_lt_of_card_filter_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) {c : ℝ}
    (hfilt : (G.spectrumMultiset.filter (fun x ↦ c ≤ x)).card ≤ 1) :
    G.adjEigenvalues ⟨1, hcard⟩ < c := by
  by_contra! hge
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩; let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
  have h0 : c ≤ G.adjEigenvalues i₀ :=
    hge.trans (G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.zero_le 1)))
  have hne : i₀ ≠ i₁ := fun h ↦ by have := Fin.ext_iff.mp h; simp [i₀, i₁] at this
  have hcount : 2 ≤ (G.spectrumMultiset.filter (fun x ↦ c ≤ x)).card := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.filter_map, Multiset.card_map]
    change 2 ≤ (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ c ≤ G.adjEigenvalues i)).card
    refine (Finset.card_pair hne) ▸ Finset.card_le_card fun i hi ↦ ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simp [h0]
    · rw [Finset.mem_singleton.mp hi']; simp [hge, i₁]
  omega
private lemma one_le_adjEigenvalues_one_twoK2Graph :
    1 ≤ twoK2Graph.adjEigenvalues ⟨1, by decide⟩ := by
  have htopIso : (⊤ : SimpleGraph (Fin 2)) ≃g pathGraph 2 :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide }
  have hadj : twoK2Graph.adjMatrix ℝ =
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).adjMatrix ℝ := by
    ext (i | i) (j | j) <;> simp [adjMatrix_apply]
  have hspec : twoK2Graph.spectrumMultiset = {1, -1, 1, -1} := by
    have hchar : (twoK2Graph.adjMatrix ℝ).charpoly =
        (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1) := by
      rw [hadj, charpoly_adjMatrix_sum, htopIso.charpoly_adjMatrix_eq ℝ,
        charpoly_adjMatrix_pathGraph_two]
    have hne : (Polynomial.X : ℝ[X]) ^ 2 - 1 ≠ 0 := fun h ↦ by
      have := congrArg (Polynomial.eval 0) h; norm_num at this
    rw [spectrumMultiset_def, hchar, Polynomial.roots_mul (mul_ne_zero hne hne),
      show (Polynomial.X : ℝ[X]) ^ 2 - 1 = Polynomial.X ^ 2 - Polynomial.C (1 ^ 2) by simp,
      roots_quadratic_sq_real]; rfl
  by_contra! hlt
  have hle0 : ∀ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)), i ≠ ⟨0, by decide⟩ →
      twoK2Graph.adjEigenvalues i < 1 := fun i hi ↦
    lt_of_le_of_lt (twoK2Graph.adjEigenvalues_antitone (Fin.le_def.mpr (by
      have hne : i.val ≠ 0 := Fin.val_ne_of_ne hi; dsimp; omega))) hlt
  have hfilt : (twoK2Graph.spectrumMultiset.filter (fun x ↦ 1 ≤ x)).card ≤ 1 := by
    rw [twoK2Graph.spectrumMultiset_eq_map_adjEigenvalues, Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter (fun i ↦ 1 ≤ twoK2Graph.adjEigenvalues i)).card ≤ 1
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij; by_cases hi0 : i = ⟨0, by decide⟩
    · subst hi0; linarith [hle0 j (Ne.symm hij)]
    · linarith [hle0 i hi0]
  rw [hspec] at hfilt; norm_num at hfilt
private lemma isEmpty_twoK2Graph_of_adjEigenvalues_one_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hlt : G.adjEigenvalues ⟨1, hcard⟩ < 1) : IsEmpty (twoK2Graph ↪g G) :=
  ⟨fun f ↦ by
    have hle := adjEigenvalues_le_of_embedding f ⟨1, by decide⟩
    have hc : Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) ⟨1, by decide⟩ = ⟨1, hcard⟩ :=
      Fin.ext rfl
    rw [hc] at hle; linarith [one_le_adjEigenvalues_one_twoK2Graph]⟩
private lemma pos_adjEigenvalues_one_pathGraph_four :
    0 < (pathGraph 4).adjEigenvalues ⟨1, by decide⟩ := by
  have heq := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 4 ⟨1, by decide⟩
  rw [show Fin.cast (Fintype.card_fin 4).symm ⟨1, by decide⟩ =
      (⟨1, by decide⟩ : Fin (Fintype.card (Fin 4))) from Fin.ext rfl,
    pathAdjEigenvalue_apply] at heq; rw [heq]
  linarith [Real.cos_pos_of_mem_Ioo (x := ((1 : ℝ) + 1) * Real.pi / ((4 : ℝ) + 1))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
private lemma isEmpty_iso_doubleStar_sum_bot {V : Type*} (G : SimpleGraph V) (a b : ℕ) {k : ℕ}
    (hk : 1 ≤ k) : IsEmpty (doubleStar a b ≃g (G ⊕g (⊥ : SimpleGraph (Fin k)))) :=
  ⟨fun e ↦ by
    have hno : ∀ w, ¬ (G ⊕g (⊥ : SimpleGraph (Fin k))).Adj (.inr ⟨0, hk⟩) w := fun
      | .inl u, h => not_adj_sum_inl_inr u _ h.symm | .inr _, h => sum_adj_inr.mp h
    have hex : ∀ x : Option (Fin a) ⊕ Option (Fin b), ∃ y, (doubleStar a b).Adj x y := fun
      | .inl none => ⟨.inr none, by simp⟩ | .inl (some _) => ⟨.inl none, by simp⟩
      | .inr none => ⟨.inl none, by simp⟩ | .inr (some _) => ⟨.inr none, by simp⟩
    obtain ⟨y, hy⟩ := hex (e.symm (.inr ⟨0, hk⟩))
    have hadj := e.map_adj_iff.mpr hy; rw [e.apply_symm_apply] at hadj; exact hno (e y) hadj⟩
private def sumBotEqZeroIso {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : k = 0) :
    G ⊕g (⊥ : SimpleGraph (Fin k)) ≃g G where
  toFun | .inl u => u | .inr i => (hk ▸ i : Fin 0).elim0
  invFun u := .inl u
  left_inv | .inl _ => rfl | .inr i => (hk ▸ i : Fin 0).elim0
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | i <;> [skip; exact (hk ▸ i : Fin 0).elim0]
    rcases y with v | j <;> [exact sum_adj_inl.symm; exact (hk ▸ j : Fin 0).elim0]

/-! ### 1. Introductory Witnesses, Bipartite Symmetry, Double Star Bridge Join, and Star Case -/

/-- Explicit graph isomorphism $P_2(0, n) \cong K_{1, n+1}$. -/
def doubleStarZeroIsoCompleteBipartite (n : ℕ) :
    doubleStar 0 n ≃g completeBipartiteGraph (Fin 1) (Fin (n + 1)) where
  toFun
    | .inl none => .inr 0 | .inl (some i) => i.elim0
    | .inr none => .inl 0 | .inr (some j) => .inr j.succ
  invFun | .inl _ => .inr none | .inr k => Fin.cases (.inl none) (fun j ↦ .inr (some j)) k
  left_inv
    | .inl none => rfl | .inl (some i) => i.elim0 | .inr none => rfl | .inr (some _) => by simp
  right_inv | .inl u => by rw [Subsingleton.elim u 0] | .inr k => Fin.cases rfl (fun _ ↦ rfl) k
  map_rel_iff' {x y} := by
    rcases x with (_ | i) | (_ | j) <;> try exact i.elim0
    all_goals
      rcases y with (_ | i') | (_ | j') <;> try exact i'.elim0
      all_goals simp [completeBipartiteGraph_adj]
@[simp] theorem doubleStarZeroIsoCompleteBipartite_apply_inl_none (n : ℕ) :
    doubleStarZeroIsoCompleteBipartite n (.inl none) = .inr 0 := rfl
@[simp] theorem doubleStarZeroIsoCompleteBipartite_apply_inr_none (n : ℕ) :
    doubleStarZeroIsoCompleteBipartite n (.inr none) = .inl 0 := rfl
@[simp] theorem doubleStarZeroIsoCompleteBipartite_apply_inr_some (n : ℕ) (j : Fin n) :
    doubleStarZeroIsoCompleteBipartite n (.inr (some j)) = .inr j.succ := rfl
@[simp] theorem doubleStarZeroIsoCompleteBipartite_symm_apply_inl (n : ℕ) (u : Fin 1) :
    (doubleStarZeroIsoCompleteBipartite n).symm (.inl u) = .inr none := rfl
/-- The star $P_2(0, n) \cong K_{1, n+1}$ has real spectrum multiset
$\{\sqrt{n+1}, -\sqrt{n+1}\}$ together with $n$ copies of $0$. -/
theorem spectrumMultiset_doubleStar_zero (n : ℕ) :
    (doubleStar 0 n).spectrumMultiset =
      {Real.sqrt (n + 1), -Real.sqrt (n + 1)} + Multiset.replicate n 0 := by
  rw [(doubleStarZeroIsoCompleteBipartite n).spectrumMultiset_eq]
  have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hchar : ((completeBipartiteGraph (Fin 1) (Fin (n + 1))).adjMatrix ℝ).charpoly =
      (Polynomial.X : ℝ[X]) ^ n *
        (Polynomial.X ^ 2 - Polynomial.C (Real.sqrt ((n : ℝ) + 1) ^ 2)) := by
    rw [← charpoly_adjMatrix_int_map,
      charpoly_adjMatrix_completeBipartiteGraph_int (by omega) (by omega),
      show 1 + (n + 1) - 2 = n by omega]
    simp [Polynomial.map_mul, Polynomial.map_sub, hsq]
  have hne1 : (Polynomial.X : ℝ[X]) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have hne2 : (Polynomial.X : ℝ[X]) ^ 2 -
      Polynomial.C (Real.sqrt ((n : ℝ) + 1) ^ 2) ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h; rw [hsq] at this; simp at this; linarith
  rw [spectrumMultiset_def, hchar, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
    roots_X_pow_real, roots_quadratic_sq_real, add_comm]
/-- The star graph $K_{1,4}$ has real adjacency spectrum multiset $\{2, 0, 0, 0, -2\}$. -/
theorem spectrumMultiset_completeBipartiteGraph_one_four :
    (completeBipartiteGraph (Fin 1) (Fin 4)).spectrumMultiset = {2, 0, 0, 0, -2} := by
  rw [← (doubleStarZeroIsoCompleteBipartite 3).spectrumMultiset_eq,
    spectrumMultiset_doubleStar_zero]
  have hr : Real.sqrt ((3 : ℕ) + 1) = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hr]; ext x
  simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_cons, Multiset.count_singleton]
  by_cases hx0 : x = 0; · subst hx0; norm_num
  · simp [hx0, Ne.symm hx0]
/-- The disjoint union $C_4 + K_1$ has real adjacency spectrum multiset $\{2, 0, 0, 0, -2\}$. -/
theorem spectrumMultiset_cycleGraph_four_sum_bot :
    (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).spectrumMultiset = {2, 0, 0, 0, -2} := by
  rw [← (areCospectral_iff_spectrumMultiset_eq _ _).mp
    areCospectral_completeBipartiteGraph_one_four_cycleGraph_four_sum_bot]
  exact spectrumMultiset_completeBipartiteGraph_one_four
/-- The star graph $K_{1,4}$ is a tree. -/
theorem isTree_completeBipartiteGraph_one_four :
    (completeBipartiteGraph (Fin 1) (Fin 4)).IsTree :=
  (doubleStarZeroIsoCompleteBipartite 3).isTree_iff.mp (isTree_doubleStar 0 3)
/-- The star graph $K_{1,4}$ is connected. -/
theorem connected_completeBipartiteGraph_one_four :
    (completeBipartiteGraph (Fin 1) (Fin 4)).Connected :=
  isTree_completeBipartiteGraph_one_four.connected
/-- The disjoint union $C_4 + K_1$ is not connected. -/
theorem not_connected_cycleGraph_four_sum_bot :
    ¬ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Connected := fun hconn ↦ by
  obtain ⟨p⟩ := hconn.preconnected (.inl 0) (.inr 0)
  have hleft : ∀ {x y : Fin 4 ⊕ Fin 1},
      (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).Walk x y → x.isLeft = y.isLeft := by
    intro x y q; induction q with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      rcases a with a | a <;> rcases b with b | b
      · exact ih
      · exact False.elim (not_adj_sum_inl_inr a b hadj)
      · exact False.elim (not_adj_sum_inl_inr b a hadj.symm)
      · exact ih
  exact Bool.noConfusion (hleft p)
/-- The disjoint union $C_4 + K_1$ is not acyclic, since `{.inl 0, .inl 1}` is not a bridge. -/
theorem not_isAcyclic_cycleGraph_four_sum_bot :
    ¬ (cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))).IsAcyclic := fun hacyc ↦ by
  let G : SimpleGraph (Fin 4 ⊕ Fin 1) := cycleGraph 4 ⊕g (⊥ : SimpleGraph (Fin 1))
  let e₀ : Sym2 (Fin 4 ⊕ Fin 1) := s(.inl 0, .inl 1)
  have hadj01 : G.Adj (.inl 0) (.inl 1) := sum_adj_inl.mpr (by decide)
  have hbr : G.IsBridge e₀ := isAcyclic_iff_forall_adj_isBridge.mp hacyc hadj01
  have step {i j : Fin 4} (hc : (cycleGraph 4).Adj i j)
      (hne : (s(.inl i, .inl j) : Sym2 (Fin 4 ⊕ Fin 1)) ≠ e₀) :
      (G.deleteEdges {e₀}).Reachable (.inl i) (.inl j) :=
    Adj.reachable (deleteEdges_adj.mpr ⟨sum_adj_inl.mpr hc, by simpa using hne⟩)
  exact isBridge_iff.mp hbr ((step (j := 3) (by decide) (by decide)).trans
    ((step (j := 2) (by decide) (by decide)).trans (step (j := 1) (by decide) (by decide))))
/-- A finite simple graph is bipartite if and only if $-\theta$ and $\theta$ have equal algebraic
multiplicity for every $\theta \in \mathbb{R}$. -/
theorem isBipartite_iff_eigenvalueMultiplicity_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔ ∀ θ : ℝ, G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ := by
  refine ⟨fun hG θ ↦ Colorable.eigenvalueMultiplicity_neg hG θ, fun hsym ↦ ?_⟩
  rw [G.isBipartite_iff_forall_trace_adjMatrix_odd_eq_zero]; intro k hk
  apply Nat.cast_eq_zero (R := ℝ).mp
  rw [trace_adjMatrix_pow_nat_to_real, G.trace_adjMatrix_pow_eq_sum_eigenvalueMultiplicity k]
  set S := G.spectrumMultiset.toFinset
  have hmem_neg : ∀ μ : ℝ, -μ ∈ S ↔ μ ∈ S := fun μ ↦ by
    simp only [S, Multiset.mem_toFinset, mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
      hsym μ]
  have hbij : ∑ μ ∈ S, μ ^ k * (G.eigenvalueMultiplicity μ : ℝ) =
      ∑ μ ∈ S, (-μ) ^ k * (G.eigenvalueMultiplicity (-μ) : ℝ) :=
    Finset.sum_equiv (Equiv.neg ℝ) (fun μ ↦ (hmem_neg μ).symm) fun μ _ ↦ by
      rw [Equiv.neg_apply, neg_neg]
  have hneg_sum : ∑ μ ∈ S, (-μ) ^ k * (G.eigenvalueMultiplicity (-μ) : ℝ) =
      -(∑ μ ∈ S, μ ^ k * (G.eigenvalueMultiplicity μ : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hk.neg_pow, hsym μ, neg_mul]
  linarith
/-- A finite simple graph is bipartite iff its real spectrum multiset is negation-invariant. -/
theorem isBipartite_iff_spectrumMultiset_map_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔ G.spectrumMultiset.map Neg.neg = G.spectrumMultiset := by
  rw [isBipartite_iff_eigenvalueMultiplicity_neg, Multiset.ext]; refine forall_congr' fun θ ↦ ?_
  have hcount := Multiset.count_map_eq_count' Neg.neg G.spectrumMultiset neg_injective (-θ)
  rw [neg_neg] at hcount
  rw [hcount, count_spectrumMultiset_eq_eigenvalueMultiplicity,
    count_spectrumMultiset_eq_eigenvalueMultiplicity]
/-- Explicit isomorphism exhibiting $P_2(a, b)$ as the bridge join of $K_{1, a}$ and $K_{1, b}$. -/
def doubleStarIsoBridgeJoin (a b : ℕ) :
    doubleStar a b ≃g
      bridgeJoin (completeBipartiteGraph (Fin 1) (Fin a))
        (completeBipartiteGraph (Fin 1) (Fin b)) (.inl 0) (.inl 0) where
  toFun
    | .inl none => .inl (.inl 0) | .inl (some i) => .inl (.inr i)
    | .inr none => .inr (.inl 0) | .inr (some j) => .inr (.inr j)
  invFun
    | .inl (.inl _) => .inl none | .inl (.inr i) => .inl (some i)
    | .inr (.inl _) => .inr none | .inr (.inr j) => .inr (some j)
  left_inv | .inl none | .inl (some _) | .inr none | .inr (some _) => rfl
  right_inv
    | .inl (.inl u) => by rw [Subsingleton.elim u 0] | .inl (.inr _) => rfl
    | .inr (.inl u) => by rw [Subsingleton.elim u 0] | .inr (.inr _) => rfl
  map_rel_iff' {x y} := by
    rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;>
      simp [completeBipartiteGraph_adj]
@[simp] theorem doubleStarIsoBridgeJoin_apply_inl_none (a b : ℕ) :
    doubleStarIsoBridgeJoin a b (.inl none) = .inl (.inl 0) := rfl
@[simp] theorem doubleStarIsoBridgeJoin_apply_inl_some (a b : ℕ) (i : Fin a) :
    doubleStarIsoBridgeJoin a b (.inl (some i)) = .inl (.inr i) := rfl
@[simp] theorem doubleStarIsoBridgeJoin_apply_inr_none (a b : ℕ) :
    doubleStarIsoBridgeJoin a b (.inr none) = .inr (.inl 0) := rfl
@[simp] theorem doubleStarIsoBridgeJoin_apply_inr_some (a b : ℕ) (j : Fin b) :
    doubleStarIsoBridgeJoin a b (.inr (some j)) = .inr (.inr j) := rfl
/-- Every double star $P_2(a, b)$ has diameter at most $3$. -/
theorem diam_doubleStar_le_three (a b : ℕ) : (doubleStar a b).diam ≤ 3 := by
  have walkL : ∀ x : Option (Fin a), ∃ p : (doubleStar a b).Walk (.inl x) (.inl none),
      p.length ≤ 1 := fun
    | none => ⟨.nil, Nat.zero_le 1⟩ | some _ => ⟨.cons (by simp) .nil, le_rfl⟩
  have walkR : ∀ y : Option (Fin b), ∃ q : (doubleStar a b).Walk (.inr none) (.inr y),
      q.length ≤ 1 := fun
    | none => ⟨.nil, Nat.zero_le 1⟩ | some _ => ⟨.cons (by simp) .nil, le_rfl⟩
  have hmid : (doubleStar a b).Adj (.inl none) (.inr none) := by simp
  have hdist : ∀ u v : Option (Fin a) ⊕ Option (Fin b), (doubleStar a b).dist u v ≤ 3 := by
    rintro (x | x) (y | y)
    · obtain ⟨p, hp⟩ := walkL x; obtain ⟨q, hq⟩ := walkL y
      exact (dist_le (p.append q.reverse)).trans (by simp; omega)
    · obtain ⟨p, hp⟩ := walkL x; obtain ⟨q, hq⟩ := walkR y
      exact (dist_le (p.append (.cons hmid q))).trans (by simp; omega)
    · obtain ⟨p, hp⟩ := walkR x; obtain ⟨q, hq⟩ := walkL y
      exact (dist_le (p.reverse.append (.cons hmid.symm q.reverse))).trans (by simp; omega)
    · obtain ⟨p, hp⟩ := walkR x; obtain ⟨q, hq⟩ := walkR y
      exact (dist_le (p.reverse.append q)).trans (by simp; omega)
  obtain ⟨u, v, huv⟩ := (doubleStar a b).exists_dist_eq_diam
  exact huv ▸ hdist u v
/-- Whenever $a \ge 1$ and $b \ge 1$, the double star $P_2(a, b)$ has diameter $3$. -/
theorem diam_doubleStar_eq_three {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (doubleStar a b).diam = 3 := by
  apply le_antisymm (diam_doubleStar_le_three a b)
  have hconn := (isTree_doubleStar a b).connected
  let u : Option (Fin a) ⊕ Option (Fin b) := .inl (some ⟨0, ha⟩)
  let v : Option (Fin a) ⊕ Option (Fin b) := .inr (some ⟨0, hb⟩)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hlen : ∀ {x y : Option (Fin a) ⊕ Option (Fin b)} (q : (doubleStar a b).Walk x y),
      x = u → y = v → 3 ≤ q.length := by
    intro x y q hx hy; rcases q with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨_, _⟩⟩⟩
    · subst hx; simp [u, v] at hy
    · subst hx hy; simp [u, v] at h₁
    · subst hx hy; rename_i w; rcases w with (_ | _) | (_ | _) <;> simp [u, v] at h₁ h₂
    · simp only [Walk.length_cons]; omega
  exact (hp ▸ hlen p rfl rfl).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
/-- Whenever $n + 1 = x y$ with $x, y \ge 1$, $P_2(0, n)$ is cospectral to
$K_{x, y} + (x - 1)(y - 1) K_1$. -/
theorem areCospectral_doubleStar_zero_completeBipartite_sum_bot {n x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x * y = n + 1) :
    (doubleStar 0 n).AreCospectral
      (completeBipartiteGraph (Fin x) (Fin y) ⊕g
        (⊥ : SimpleGraph (Fin ((x - 1) * (y - 1))))) := by
  rw [areCospectral_iff_charpoly_int,
    (doubleStarZeroIsoCompleteBipartite n).charpoly_adjMatrix_eq ℤ,
    charpoly_adjMatrix_completeBipartiteGraph_int (by omega) (by omega),
    charpoly_adjMatrix_sum, charpoly_adjMatrix_completeBipartiteGraph_int hx hy, charpoly_bot_fin]
  have hexp : x + y - 2 + (x - 1) * (y - 1) = n := by
    obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le hx; obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le hy
    rw [show 1 + x' + (1 + y') - 2 = x' + y' by omega, show 1 + x' - 1 = x' by omega,
      show 1 + y' - 1 = y' by omega]; nlinarith
  rw [show 1 + (n + 1) - 2 = n by omega, show 1 * (n + 1) = x * y by omega]
  calc Polynomial.X ^ n * (Polynomial.X ^ 2 - Polynomial.C ((x * y : ℕ) : ℤ))
      = Polynomial.X ^ (x + y - 2 + (x - 1) * (y - 1)) *
          (Polynomial.X ^ 2 - Polynomial.C ((x * y : ℕ) : ℤ)) := by rw [hexp]
    _ = Polynomial.X ^ (x + y - 2) * (Polynomial.X ^ 2 - Polynomial.C ((x * y : ℕ) : ℤ)) *
          Polynomial.X ^ ((x - 1) * (y - 1)) := by rw [pow_add]; ring
/-- Whenever $x, y \ge 2$, $P_2(0, n)$ is not isomorphic to $K_{x, y} + (x - 1)(y - 1) K_1$. -/
theorem isEmpty_iso_doubleStar_zero_completeBipartite_sum_bot {n x y : ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) :
    IsEmpty (doubleStar 0 n ≃g
      (completeBipartiteGraph (Fin x) (Fin y) ⊕g
        (⊥ : SimpleGraph (Fin ((x - 1) * (y - 1)))))) :=
  isEmpty_iso_doubleStar_sum_bot _ 0 n (Nat.mul_pos (by omega) (by omega))
private def pathFourEmbeddingDoubleNestedOfTwoLe {h : ℕ} {s t : Fin h → ℕ} (hh : 2 ≤ h)
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ j, 1 ≤ t j) : pathGraph 4 ↪g doubleNestedGraph s t :=
  let f : Fin 4 → DoubleNestedVert s t
    | 0 => .inr ⟨⟨h - 1, by omega⟩, ⟨0, ht _⟩⟩ | 1 => .inl ⟨⟨0, by omega⟩, ⟨0, hs _⟩⟩
    | 2 => .inr ⟨⟨0, by omega⟩, ⟨0, ht _⟩⟩ | 3 => .inl ⟨⟨h - 1, by omega⟩, ⟨0, hs _⟩⟩
  let tag : DoubleNestedVert s t → ℕ × ℕ
    | .inl ⟨i, _⟩ => (0, i.val) | .inr ⟨j, _⟩ => (1, j.val)
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h1 : (tag (f a)).1 = (tag (f b)).1 := congrArg (fun p ↦ (tag p).1) hab
    have h2 : (tag (f a)).2 = (tag (f b)).2 := congrArg (fun p ↦ (tag p).2) hab
    fin_cases a <;> fin_cases b <;> dsimp [f, tag] at h1 h2 ⊢ <;> omega
  { toFun := f, inj' := hinj
    map_rel_iff' := fun {a b} ↦ by
      change (doubleNestedGraph s t).Adj (f a) (f b) ↔ (pathGraph 4).Adj a b
      fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj] <;> omega }
private def completeBipartiteCongrIso {x x' y y' : ℕ} (hx : x = x') (hy : y = y') :
    completeBipartiteGraph (Fin x) (Fin y) ≃g completeBipartiteGraph (Fin x') (Fin y') := by
  subst hx hy; exact Iso.refl
private def completeBipartiteCommIso (x y : ℕ) :
    completeBipartiteGraph (Fin x) (Fin y) ≃g completeBipartiteGraph (Fin y) (Fin x) where
  toEquiv := Equiv.sumComm (Fin x) (Fin y)
  map_rel_iff' {a b} := by
    rcases a with _ | _ <;> rcases b with _ | _ <;> simp [completeBipartiteGraph_adj]
private lemma card_edgeFinset_completeBipartite_fin (x y : ℕ) :
    (completeBipartiteGraph (Fin x) (Fin y)).edgeFinset.card = x * y := by
  let U : Finset (Fin x ⊕ Fin y) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let W : Finset (Fin x ⊕ Fin y) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hbip : (completeBipartiteGraph (Fin x) (Fin y)).IsBipartiteWith U W :=
    { disjoint := Set.disjoint_left.mpr (by
        rintro (a | b) hvU hvW <;> [simp [W] at hvW; simp [U] at hvU])
      mem_of_adj := by
        rintro (a | b) (a' | b') hadj <;> simp [completeBipartiteGraph_adj, U, W] at hadj ⊢ }
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip]
  have hdeg : ∀ a : Fin x,
      (completeBipartiteGraph (Fin x) (Fin y)).degree (.inl a) = y := fun a ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (completeBipartiteGraph (Fin x) (Fin y)).neighborFinset (.inl a) = W := by
      ext (u | w) <;> simp [W, mem_neighborFinset, completeBipartiteGraph_adj]
    rw [hnb]; simp [W]
  simp [U, hdeg]
private lemma card_edgeFinset_eq_zero_of_eq_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G = ⊥) : G.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he; rcases Sym2.mk_surjective e with ⟨⟨u, v⟩, rfl⟩
  have hadj := mem_edgeFinset.mp he; subst h; exact hadj
private lemma card_edgeFinset_sum_bot {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin k))).edgeFinset.card = G.edgeFinset.card := by
  classical
  have htr : (((G ⊕g (⊥ : SimpleGraph (Fin k))).adjMatrix ℕ) ^ 2).trace =
      ((G.adjMatrix ℕ) ^ 2).trace := by
    rw [adjMatrix_sum, sq, sq, Matrix.fromBlocks_multiply]
    simp [adjMatrix_bot, Matrix.trace, Fintype.sum_sum_type]
  rw [trace_adjMatrix_sq_nat, trace_adjMatrix_sq_nat] at htr; omega
private lemma isDeterminedBySpectrum_doubleStar_zero_of_prime {n : ℕ} (hp : Nat.Prime (n + 1)) :
    (doubleStar 0 n).IsDeterminedBySpectrum := by
  have hn1 : 1 ≤ n := by have := hp.two_le; omega
  rw [isDeterminedBySpectrum_def]; intro m H _ hcos
  have hm : m = n + 2 := by
    have hc := hcos.card_eq
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc; omega
  have hbip : H.IsBipartite :=
    hcos.isBipartite_iff.mp (isChainGraph_doubleStar 0 n).isBipartite
  have hfilt_pos : ∀ {c : ℝ}, 0 < c →
      (H.spectrumMultiset.filter (fun x ↦ c ≤ x)).card ≤ 1 := fun {c} hc ↦ by
    rw [← (areCospectral_iff_spectrumMultiset_eq _ _).mp hcos, spectrumMultiset_doubleStar_zero,
      Multiset.filter_add]
    have h0 : (Multiset.replicate n (0 : ℝ)).filter (fun x ↦ c ≤ x) = 0 := by
      rw [Multiset.filter_eq_nil]; intro a ha; rw [(Multiset.mem_replicate.mp ha).2]; linarith
    have hneg : ¬ c ≤ -Real.sqrt ((n : ℝ) + 1) := by
      have : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _; linarith
    rw [h0, add_zero, Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    split_ifs <;> simp [hneg] at *
  have hm2 : 2 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have h2K2 : IsEmpty (twoK2Graph ↪g H) :=
    isEmpty_twoK2Graph_of_adjEigenvalues_one_lt hm2
      (adjEigenvalues_one_lt_of_card_filter_le_one hm2 (hfilt_pos zero_lt_one))
  have hP4 : IsEmpty (pathGraph 4 ↪g H) := ⟨fun f ↦ by
    have hle := adjEigenvalues_le_of_embedding f ⟨1, by decide⟩
    have hlt := adjEigenvalues_one_lt_of_card_filter_le_one hm2
      (hfilt_pos pos_adjEigenvalues_one_pathGraph_four)
    have hcast : Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) ⟨1, by decide⟩ =
        ⟨1, hm2⟩ := Fin.ext rfl
    rw [hcast] at hle; linarith⟩
  have hchain : H.IsChainGraph :=
    isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.mpr ⟨hbip, h2K2⟩
  have hedge : H.edgeFinset.card = n + 1 := by
    rw [← hcos.card_edgeFinset_eq,
      (doubleStarZeroIsoCompleteBipartite n).areCospectral.card_edgeFinset_eq,
      card_edgeFinset_completeBipartite_fin, one_mul]
  rcases hchain.eq_bot_or_exists_iso_doubleNestedGraph_sum_bot with ⟨hbot, _⟩ |
      ⟨_, h, hh, s, t, hs, ht, ⟨eDNG⟩⟩
  · have h0 := card_edgeFinset_eq_zero_of_eq_bot hbot; omega
  · have hh1 : h = 1 := by
      by_contra hhne
      exact hP4.false ((Embedding.sumInl.comp
        (pathFourEmbeddingDoubleNestedOfTwoLe (by omega) hs ht)).trans eDNG.symm.toEmbedding)
    subst hh1; set k := {v : Fin m | H.IsIsolated v}.ncard
    let eKB : H ≃g completeBipartiteGraph (Fin (s 0)) (Fin (t 0)) ⊕g (⊥ : SimpleGraph (Fin k)) :=
      eDNG.trans (Iso.sumCongr
        ((doubleNestedGraphCongrIso rfl (fun i ↦ by fin_cases i; rfl)
          (fun j ↦ by fin_cases j; rfl)).trans
          (doubleNestedGraphOneIsoCompleteBipartite (s 0) (t 0))) Iso.refl)
    have hxy : s 0 * t 0 = n + 1 := by
      have he := eKB.areCospectral.card_edgeFinset_eq
      rw [hedge, card_edgeFinset_sum_bot, card_edgeFinset_completeBipartite_fin] at he
      exact he.symm
    have hv : s 0 + t 0 + k = n + 2 := by
      have hv0 := Fintype.card_congr eKB.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin] at hv0; omega
    rcases hp.eq_one_or_self_of_dvd (s 0) ⟨t 0, hxy.symm⟩ with hs0 | hs0
    · have ht0 : t 0 = n + 1 := by nlinarith
      exact ⟨(doubleStarZeroIsoCompleteBipartite n).trans
        ((completeBipartiteCongrIso hs0.symm ht0.symm).trans
          ((sumBotEqZeroIso _ (by omega : k = 0)).symm.trans eKB.symm))⟩
    · have ht0 : t 0 = 1 := by nlinarith [hp.pos]
      exact ⟨(doubleStarZeroIsoCompleteBipartite n).trans
        ((completeBipartiteCommIso 1 (n + 1)).trans
          ((completeBipartiteCongrIso hs0.symm ht0.symm).trans
            ((sumBotEqZeroIso _ (by omega : k = 0)).symm.trans eKB.symm)))⟩
/-- For $n \ge 1$, $P_2(0, n) \cong K_{1, n+1}$ is DS if and only if $n + 1$ is prime. -/
theorem isDeterminedBySpectrum_doubleStar_zero_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (doubleStar 0 n).IsDeterminedBySpectrum ↔ Nat.Prime (n + 1) := by
  refine ⟨fun hds ↦ ?_, isDeterminedBySpectrum_doubleStar_zero_of_prime⟩
  by_contra hnp
  obtain ⟨x, ⟨y, hy⟩, hx2, hxn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  have hy2 : 2 ≤ y := by nlinarith
  have hcos := areCospectral_doubleStar_zero_completeBipartite_sum_bot (by omega) (by omega) hy.symm
  exact (isEmpty_iso_doubleStar_zero_completeBipartite_sum_bot hx2 hy2).false
    (hds.nonempty_iso hcos).some
/-- Unconditional DS criterion for $P_2(0, n)$: $n = 0$ or $n + 1$ is prime. -/
theorem isDeterminedBySpectrum_doubleStar_zero_iff (n : ℕ) :
    (doubleStar 0 n).IsDeterminedBySpectrum ↔ n = 0 ∨ Nat.Prime (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine iff_of_true ?_ (Or.inl rfl)
    let eTop : completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toFun := fun | .inl _ => 0 | .inr _ => 1, invFun := fun | 0 => .inl 0 | 1 => .inr 0
        left_inv := by rintro (u | v) <;> [fin_cases u; fin_cases v] <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := by
          rintro (u | v) (u' | v') <;> [fin_cases u; fin_cases u; fin_cases v; fin_cases v] <;>
            [fin_cases u'; fin_cases v'; fin_cases u'; fin_cases v'] <;> decide }
    exact (doubleStarZeroIsoCompleteBipartite 0).isDeterminedBySpectrum_iff.mpr
      (eTop.isDeterminedBySpectrum_iff.mpr isDeterminedBySpectrum_top)
  · rw [isDeterminedBySpectrum_doubleStar_zero_iff_of_one_le (by omega)]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hn0⟩
/-- The $3$-vertex double star $P_2(1, 0) \cong K_{1, 2}$ is determined by its spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_zero :
    (doubleStar 1 0).IsDeterminedBySpectrum :=
  (doubleStarCommIso 1 0).isDeterminedBySpectrum_iff.mpr
    ((isDeterminedBySpectrum_doubleStar_zero_iff 1).mpr (Or.inr Nat.prime_two))

/-! ### 2. Characteristic Polynomial and Spectrum of $P_2(a, b)$ -/

private def completeBipartiteOneInduceNeIsoBot (m : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin m)).induce {v | v ≠ .inl 0} ≃g
      (⊥ : SimpleGraph (Fin m)) where
  toFun v := match hv : v.1 with
    | .inl u => False.elim (v.2 (hv ▸ congrArg Sum.inl (Subsingleton.elim u 0))) | .inr j => j
  invFun j := ⟨.inr j, by simp⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    rcases x with u | j <;> [exact False.elim (hx (congrArg Sum.inl (Subsingleton.elim u 0))); rfl]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u | i, hx⟩
    · exact False.elim (hx (congrArg Sum.inl (Subsingleton.elim u 0)))
    · rcases y with ⟨v | j, hy⟩
      · exact False.elim (hy (congrArg Sum.inl (Subsingleton.elim v 0)))
      · simp [completeBipartiteGraph_adj]
private lemma charpoly_completeBipartite_one {R : Type*} [CommRing R] (m : ℕ) :
    ((completeBipartiteGraph (Fin 1) (Fin m)).adjMatrix R).charpoly =
      if m = 0 then Polynomial.X
      else Polynomial.X ^ (m - 1) * (Polynomial.X ^ 2 - Polynomial.C (m : R)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte]
    let _ : Unique (Fin 1 ⊕ Fin 0) :=
      { default := .inl 0
        uniq := fun | .inl u => congrArg Sum.inl (Subsingleton.elim u 0) | .inr i => i.elim0 }
    exact charpoly_adjMatrix_of_unique _ R
  · simp only [hm0, ↓reduceIte]
    rw [← charpoly_adjMatrix_int_map,
      charpoly_adjMatrix_completeBipartiteGraph_int (by omega) (by omega)]
    simp [Polynomial.map_mul, Polynomial.map_sub, show 1 + m - 2 = m - 1 by omega]
/-- Bridge recurrence $\phi(P_2(a, b)) = \phi(K_{1, a}) \phi(K_{1, b}) - X^{a + b}$. -/
theorem charpoly_doubleStar_eq_bridge {R : Type*} [CommRing R] (a b : ℕ) :
    ((doubleStar a b).adjMatrix R).charpoly =
      ((completeBipartiteGraph (Fin 1) (Fin a)).adjMatrix R).charpoly *
        ((completeBipartiteGraph (Fin 1) (Fin b)).adjMatrix R).charpoly -
        Polynomial.X ^ (a + b) := by
  rw [(doubleStarIsoBridgeJoin a b).charpoly_adjMatrix_eq R, charpoly_adjMatrix_bridgeJoin,
    (completeBipartiteOneInduceNeIsoBot a).charpoly_adjMatrix_eq R,
    (completeBipartiteOneInduceNeIsoBot b).charpoly_adjMatrix_eq R,
    charpoly_bot_fin, charpoly_bot_fin, ← pow_add]
/-- Closed-form monic adjacency characteristic polynomial of $P_2(a, b)$:
$X^{a + b + 2} - (a + b + 1) X^{a + b} + a b X^{a + b - 2}$. -/
theorem charpoly_doubleStar {R : Type*} [CommRing R] (a b : ℕ) :
    ((doubleStar a b).adjMatrix R).charpoly =
      Polynomial.X ^ (a + b + 2) - Polynomial.C ((a + b + 1 : ℕ) : R) * Polynomial.X ^ (a + b) +
        Polynomial.C ((a * b : ℕ) : R) * Polynomial.X ^ (a + b - 2) := by
  rw [charpoly_doubleStar_eq_bridge, charpoly_completeBipartite_one,
    charpoly_completeBipartite_one]
  rcases a with _ | a' <;> rcases b with _ | b'
  · simp; ring
  · simp [pow_add]; ring
  · simp [pow_add]; ring
  · have hsum : a' + 1 + (b' + 1) = a' + b' + 2 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hsum]
    simp only [pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      map_add, map_mul, map_one, map_ofNat]; ring
/-- Factored biquadratic form of $\phi(P_2(a, b))$ whenever $2 \le a + b$. -/
theorem charpoly_doubleStar_factored {R : Type*} [CommRing R] {a b : ℕ} (hab : 2 ≤ a + b) :
    ((doubleStar a b).adjMatrix R).charpoly =
      Polynomial.X ^ (a + b - 2) *
        (Polynomial.X ^ 4 - Polynomial.C ((a + b + 1 : ℕ) : R) * Polynomial.X ^ 2 +
          Polynomial.C ((a * b : ℕ) : R)) := by
  rw [charpoly_doubleStar]; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + b - 2 = d by omega, show a + b = d + 2 by omega]; simp only [pow_add]; ring
/-- Largest real adjacency eigenvalue $\lambda_1$ of $P_2(a, b)$. -/
noncomputable def doubleStarEig1 (a b : ℕ) : ℝ :=
  Real.sqrt ((((a : ℝ) + (b : ℝ) + 1) +
    Real.sqrt (((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1)) / 2)
/-- Definitional expansion of `doubleStarEig1`. -/
theorem doubleStarEig1_def (a b : ℕ) :
    doubleStarEig1 a b =
      Real.sqrt ((((a : ℝ) + (b : ℝ) + 1) +
        Real.sqrt (((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1)) / 2) := rfl
/-- Second nonnegative real adjacency eigenvalue $\lambda_2$ of $P_2(a, b)$. -/
noncomputable def doubleStarEig2 (a b : ℕ) : ℝ :=
  Real.sqrt ((((a : ℝ) + (b : ℝ) + 1) -
    Real.sqrt (((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1)) / 2)
/-- Definitional expansion of `doubleStarEig2`. -/
theorem doubleStarEig2_def (a b : ℕ) :
    doubleStarEig2 a b =
      Real.sqrt ((((a : ℝ) + (b : ℝ) + 1) -
        Real.sqrt (((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1)) / 2) := rfl
private lemma doubleStarEig_sq_relations (a b : ℕ) :
    doubleStarEig1 a b ^ 2 + doubleStarEig2 a b ^ 2 = (a : ℝ) + (b : ℝ) + 1 ∧
      doubleStarEig1 a b ^ 2 * doubleStarEig2 a b ^ 2 = (a : ℝ) * (b : ℝ) := by
  set S : ℝ := (a : ℝ) + (b : ℝ) + 1
  set Δ : ℝ := ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1
  have hdiff : S ^ 2 - Δ = 4 * (a : ℝ) * (b : ℝ) := by dsimp [S, Δ]; ring
  have hsqrt_le : Real.sqrt Δ ≤ S := (Real.sqrt_le_iff).mpr ⟨by positivity, by
    have : 0 ≤ 4 * (a : ℝ) * (b : ℝ) := by positivity
    linarith⟩
  have hsq1 : doubleStarEig1 a b ^ 2 = (S + Real.sqrt Δ) / 2 :=
    Real.sq_sqrt (by have := Real.sqrt_nonneg Δ; linarith)
  have hsq2 : doubleStarEig2 a b ^ 2 = (S - Real.sqrt Δ) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨by linarith, ?_⟩; rw [hsq1, hsq2]
  calc (S + Real.sqrt Δ) / 2 * ((S - Real.sqrt Δ) / 2)
      = (S ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
    _ = (S ^ 2 - Δ) / 4 := by rw [Real.sq_sqrt (by positivity)]
    _ = (a : ℝ) * (b : ℝ) := by rw [hdiff]; ring
/-- Whenever $2 \le a + b$, the real spectrum multiset of $P_2(a, b)$ is
$\{\lambda_1, \lambda_2, -\lambda_2, -\lambda_1\}$ together with $a + b - 2$ copies of $0$. -/
theorem spectrumMultiset_doubleStar {a b : ℕ} (hab : 2 ≤ a + b) :
    (doubleStar a b).spectrumMultiset =
      {doubleStarEig1 a b, doubleStarEig2 a b, -doubleStarEig2 a b, -doubleStarEig1 a b} +
        Multiset.replicate (a + b - 2) 0 := by
  obtain ⟨hsum, hprod⟩ := doubleStarEig_sq_relations a b
  have hsum' : doubleStarEig1 a b ^ 2 + doubleStarEig2 a b ^ 2 = ((a + b + 1 : ℕ) : ℝ) := by
    push_cast; exact hsum
  have hprod' : doubleStarEig1 a b ^ 2 * doubleStarEig2 a b ^ 2 = ((a * b : ℕ) : ℝ) := by
    push_cast; exact hprod
  have hne1 : (Polynomial.X : ℝ[X]) ^ (a + b - 2) ≠ 0 :=
    pow_ne_zero (a + b - 2) Polynomial.X_ne_zero
  have hne2 : (Polynomial.X : ℝ[X]) ^ 4 - Polynomial.C ((a + b + 1 : ℕ) : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C ((a * b : ℕ) : ℝ) ≠ 0 := by
    have hfac : (Polynomial.X : ℝ[X]) ^ 4 -
        Polynomial.C ((a + b + 1 : ℕ) : ℝ) * Polynomial.X ^ 2 + Polynomial.C ((a * b : ℕ) : ℝ) =
        ((Polynomial.X - Polynomial.C (doubleStarEig1 a b)) *
          (Polynomial.X - Polynomial.C (doubleStarEig2 a b))) *
        ((Polynomial.X - Polynomial.C (-doubleStarEig2 a b)) *
          (Polynomial.X - Polynomial.C (-doubleStarEig1 a b))) := by
      rw [← hsum', ← hprod', map_add, map_mul, map_pow, map_pow, map_neg, map_neg]; ring
    rw [hfac]
    exact mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
  rw [spectrumMultiset_def, charpoly_doubleStar_factored hab,
    Polynomial.roots_mul (mul_ne_zero hne1 hne2), roots_X_pow_real,
    roots_biquadratic_real hsum' hprod', add_comm]
/-- Specialization of `spectrumMultiset_doubleStar` to proper double stars ($a, b \ge 1$). -/
theorem spectrumMultiset_doubleStar_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (doubleStar a b).spectrumMultiset =
      {doubleStarEig1 a b, doubleStarEig2 a b, -doubleStarEig2 a b, -doubleStarEig1 a b} +
        Multiset.replicate (a + b - 2) 0 :=
  spectrumMultiset_doubleStar (by omega)
/-- Whenever $1 \le a$ and $1 \le b$, $\lambda_2 > 0$. -/
theorem doubleStarEig2_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < doubleStarEig2 a b := by
  rw [doubleStarEig2_def]; apply Real.sqrt_pos_of_pos
  set S : ℝ := (a : ℝ) + (b : ℝ) + 1
  set Δ : ℝ := ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1
  have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdiff : S ^ 2 - Δ = 4 * (a : ℝ) * (b : ℝ) := by dsimp [S, Δ]; ring
  have hsqrt_lt : Real.sqrt Δ < S :=
    (Real.sqrt_lt' (by dsimp [S]; positivity)).mpr (by nlinarith)
  linarith
/-- For all $a, b \in \mathbb{N}$, $\lambda_2(a, b) < \lambda_1(a, b)$. -/
theorem doubleStarEig2_lt_doubleStarEig1 (a b : ℕ) :
    doubleStarEig2 a b < doubleStarEig1 a b := by
  rw [doubleStarEig2_def, doubleStarEig1_def]
  set S : ℝ := (a : ℝ) + (b : ℝ) + 1
  set Δ : ℝ := ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * ((a : ℝ) + (b : ℝ)) + 1
  have hsqrt_pos : 0 < Real.sqrt Δ :=
    Real.sqrt_pos_of_pos (by dsimp [Δ]; nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))])
  have hdiff : S ^ 2 - Δ = 4 * (a : ℝ) * (b : ℝ) := by dsimp [S, Δ]; ring
  have hsqrt_le : Real.sqrt Δ ≤ S := (Real.sqrt_le_iff).mpr ⟨by positivity, by
    have : 0 ≤ 4 * (a : ℝ) * (b : ℝ) := by positivity
    linarith⟩
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-! ### Small DS Double Stars $P_2(1, 1)$, $P_2(1, 2)$, and $P_2(2, 1)$ -/

private lemma doubleStarEig2_one_lt_one_aux (n : ℕ) : doubleStarEig2 1 n < 1 := by
  rw [doubleStarEig2_def]; push_cast
  set Δ : ℝ := (1 - (n : ℝ)) ^ 2 + 2 * (1 + (n : ℝ)) + 1
  have hΔ_eq : Δ = (n : ℝ) ^ 2 + 4 := by dsimp [Δ]; ring
  have hgt : (n : ℝ) < Real.sqrt Δ := by
    rw [hΔ_eq]; exact (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hlt1 : (1 + (n : ℝ) + 1 - Real.sqrt Δ) / 2 < 1 := by linarith
  by_cases hnn : 0 ≤ (1 + (n : ℝ) + 1 - Real.sqrt Δ) / 2
  · exact (Real.sqrt_lt_sqrt hnn hlt1).trans_eq Real.sqrt_one
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; exact zero_lt_one
private lemma isChainGraph_of_areCospectral_doubleStar_one {n m : ℕ} (hn : 1 ≤ n)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] (hcos : (doubleStar 1 n).AreCospectral H) :
    H.IsChainGraph := by
  have hm : m = n + 3 := by
    have hc := hcos.card_eq
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc; omega
  have hm2 : 2 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have hbip : H.IsBipartite :=
    hcos.isBipartite_iff.mp (isChainGraph_doubleStar 1 n).isBipartite
  have hfilt : (H.spectrumMultiset.filter (fun x ↦ 1 ≤ x)).card ≤ 1 := by
    rw [← (areCospectral_iff_spectrumMultiset_eq _ _).mp hcos,
      spectrumMultiset_doubleStar_of_pos le_rfl hn, Multiset.filter_add]
    have h0 : (Multiset.replicate (1 + n - 2) (0 : ℝ)).filter (fun x ↦ 1 ≤ x) = 0 := by
      rw [Multiset.filter_eq_nil]; intro a ha; rw [(Multiset.mem_replicate.mp ha).2]; norm_num
    have h2lt : ¬ 1 ≤ doubleStarEig2 1 n := not_le.mpr (doubleStarEig2_one_lt_one_aux n)
    have hn2 : ¬ 1 ≤ -doubleStarEig2 1 n := by
      have : 0 ≤ doubleStarEig2 1 n := by rw [doubleStarEig2_def]; exact Real.sqrt_nonneg _
      linarith
    have hn1 : ¬ 1 ≤ -doubleStarEig1 1 n := by
      have : 0 ≤ doubleStarEig1 1 n := by rw [doubleStarEig1_def]; exact Real.sqrt_nonneg _
      linarith
    rw [h0, add_zero]
    simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
      h2lt, hn2, hn1, ↓reduceIte, Multiset.zero_add]
    split_ifs <;> simp
  exact isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.mpr
    ⟨hbip, isEmpty_twoK2Graph_of_adjEigenvalues_one_lt hm2
      (adjEigenvalues_one_lt_of_card_filter_le_one hm2 hfilt)⟩
/-- The $4$-vertex double star $P_2(1, 1) \cong P_4$ is determined by its spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_one :
    (doubleStar 1 1).IsDeterminedBySpectrum := by
  rw [isDeterminedBySpectrum_def]; intro m H _ hcos
  have hchain := isChainGraph_of_areCospectral_doubleStar_one le_rfl hcos
  have hchar : (H.adjMatrix ℤ).charpoly = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
    rw [← (areCospectral_iff_charpoly_int _ _).mp hcos, charpoly_doubleStar]; norm_num
  have heval0 : ((H.adjMatrix ℤ).charpoly).eval 0 = 1 := by rw [hchar]; norm_num
  have hedge : H.edgeFinset.card = 3 := by
    have he := (isTree_doubleStar 1 1).card_edgeFinset
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at he
    rw [← hcos.card_edgeFinset_eq]; omega
  rcases hchain.eq_bot_or_exists_iso_doubleNestedGraph_sum_bot with ⟨hbot, _⟩ |
      ⟨_, h, hh, s, t, hs, ht, ⟨eDNG⟩⟩
  · have h0 := card_edgeFinset_eq_zero_of_eq_bot hbot; omega
  · set k := {v : Fin m | H.IsIsolated v}.ncard
    have hk0 : k = 0 := by
      by_contra hkne; have hsum_char := eDNG.charpoly_adjMatrix_eq ℤ
      rw [charpoly_adjMatrix_sum, charpoly_bot_fin] at hsum_char
      have := congrArg (Polynomial.eval 0) hsum_char
      rw [heval0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow hkne, mul_zero] at this; omega
    have hcard : (∑ i : Fin h, s i) + (∑ j : Fin h, t j) = 4 := by
      have hc1 := hcos.card_eq; have hc2 := Fintype.card_congr eDNG.toEquiv
      rw [Fintype.card_fin, Fintype.card_sum, card_doubleNestedVert, Fintype.card_fin] at hc2
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc1; omega
    have h2h : 2 * h ≤ 4 := by
      have hs_ge := (by simp : h = ∑ _ : Fin h, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hs i)
      have ht_ge := (by simp : h = ∑ _ : Fin h, 1).trans_le (Finset.sum_le_sum fun j _ ↦ ht j)
      omega
    rcases (by omega : h = 1 ∨ h = 2) with rfl | rfl
    · let eKB : H ≃g completeBipartiteGraph (Fin (s 0)) (Fin (t 0)) :=
        eDNG.trans ((Iso.sumCongr
          ((doubleNestedGraphCongrIso rfl (fun i ↦ by fin_cases i; rfl)
            (fun j ↦ by fin_cases j; rfl)).trans
            (doubleNestedGraphOneIsoCompleteBipartite (s 0) (t 0))) Iso.refl).trans
          (sumBotEqZeroIso _ hk0))
      have hst : s 0 + t 0 = 4 := by simpa using hcard
      have hkb_char := eKB.charpoly_adjMatrix_eq ℤ
      rw [charpoly_adjMatrix_completeBipartiteGraph_int (hs 0) (ht 0),
        show s 0 + t 0 - 2 = 2 by omega] at hkb_char
      have := congrArg (Polynomial.eval 0) hkb_char; rw [heval0] at this; norm_num at this
    · simp only [Fin.sum_univ_two] at hcard
      have hs0 := hs 0; have hs1 := hs 1; have ht0 := ht 0; have ht1 := ht 1
      have heqS : ∀ i : Fin 2, s i = (![1, 1] : Fin 2 → ℕ) i := by
        intro i; fin_cases i <;> simp <;> omega
      have heqT : ∀ j : Fin 2, t j = (![1, 1] : Fin 2 → ℕ) j := by
        intro j; fin_cases j <;> simp <;> omega
      exact ⟨(doubleStarIsoDoubleNestedGraph 1 1).trans
        ((doubleNestedGraphCongrIso rfl heqS heqT).symm.trans
          ((sumBotEqZeroIso _ hk0).symm.trans eDNG.symm))⟩
/-- The $5$-vertex double star $P_2(1, 2)$ is determined by its spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_one_two :
    (doubleStar 1 2).IsDeterminedBySpectrum := by
  rw [isDeterminedBySpectrum_def]; intro m H _ hcos
  have hchain := isChainGraph_of_areCospectral_doubleStar_one (by decide) hcos
  have hchar : (H.adjMatrix ℤ).charpoly =
      Polynomial.X ^ 5 - 4 * Polynomial.X ^ 3 + 2 * Polynomial.X := by
    rw [← (areCospectral_iff_charpoly_int _ _).mp hcos, charpoly_doubleStar]; norm_num
  have hedge : H.edgeFinset.card = 4 := by
    have he := (isTree_doubleStar 1 2).card_edgeFinset
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at he
    rw [← hcos.card_edgeFinset_eq]; omega
  rcases hchain.eq_bot_or_exists_iso_doubleNestedGraph_sum_bot with ⟨hbot, _⟩ |
      ⟨_, h, hh, s, t, hs, ht, ⟨eDNG⟩⟩
  · have h0 := card_edgeFinset_eq_zero_of_eq_bot hbot; omega
  · set k := {v : Fin m | H.IsIsolated v}.ncard
    have hcard : (∑ i : Fin h, s i) + (∑ j : Fin h, t j) + k = 5 := by
      have hc1 := hcos.card_eq; have hc2 := Fintype.card_congr eDNG.toEquiv
      rw [Fintype.card_fin, Fintype.card_sum, card_doubleNestedVert, Fintype.card_fin] at hc2
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc1; omega
    have h2h : 2 * h + k ≤ 5 := by
      have hs_ge := (by simp : h = ∑ _ : Fin h, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hs i)
      have ht_ge := (by simp : h = ∑ _ : Fin h, 1).trans_le (Finset.sum_le_sum fun j _ ↦ ht j)
      omega
    rcases (by omega : h = 1 ∨ h = 2) with rfl | rfl
    · let eKB : H ≃g completeBipartiteGraph (Fin (s 0)) (Fin (t 0)) ⊕g (⊥ : SimpleGraph (Fin k)) :=
        eDNG.trans (Iso.sumCongr
          ((doubleNestedGraphCongrIso rfl (fun i ↦ by fin_cases i; rfl)
            (fun j ↦ by fin_cases j; rfl)).trans
            (doubleNestedGraphOneIsoCompleteBipartite (s 0) (t 0))) Iso.refl)
      have hxy : s 0 * t 0 = 4 := by
        have he := eKB.areCospectral.card_edgeFinset_eq
        rw [hedge, card_edgeFinset_sum_bot, card_edgeFinset_completeBipartite_fin] at he
        exact he.symm
      have hkb_char := eKB.charpoly_adjMatrix_eq ℤ
      rw [charpoly_adjMatrix_sum, charpoly_adjMatrix_completeBipartiteGraph_int (hs 0) (ht 0),
        charpoly_bot_fin, hxy] at hkb_char
      have heval1 := congrArg (Polynomial.eval 1) hkb_char
      rw [hchar] at heval1; norm_num at heval1
    · have he_dng : s 0 * t 0 + s 0 * t 1 + s 1 * t 0 = 4 := by
        have he := eDNG.areCospectral.card_edgeFinset_eq
        rw [hedge, card_edgeFinset_sum_bot, card_edgeFinset_doubleNestedGraph,
          Finset.sum_filter, Fintype.sum_prod_type] at he
        simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
          Nat.zero_lt_succ, Nat.lt_add_one, ↓reduceIte, lt_self_iff_false, add_zero] at he
        linarith
      simp only [Fin.sum_univ_two] at hcard
      have hs0 := hs 0; have hs1 := hs 1; have ht0 := ht 0; have ht1 := ht 1
      have hk0 : k = 0 := by nlinarith
      have hs0_1 : s 0 = 1 := by nlinarith
      have ht0_1 : t 0 = 1 := by nlinarith
      rcases (by omega : (s 1 = 1 ∧ t 1 = 2) ∨ (s 1 = 2 ∧ t 1 = 1)) with
          ⟨hs1_v, ht1_v⟩ | ⟨hs1_v, ht1_v⟩
      · have heqS : ∀ i : Fin 2, s i = (![1, 1] : Fin 2 → ℕ) i := by
          intro i; fin_cases i <;> simp [hs0_1, hs1_v]
        have heqT : ∀ j : Fin 2, t j = (![1, 2] : Fin 2 → ℕ) j := by
          intro j; fin_cases j <;> simp [ht0_1, ht1_v]
        exact ⟨(doubleStarIsoDoubleNestedGraph 1 2).trans
          ((doubleNestedGraphCongrIso rfl heqS heqT).symm.trans
            ((sumBotEqZeroIso _ hk0).symm.trans eDNG.symm))⟩
      · have heqS : ∀ i : Fin 2, s i = (![1, 2] : Fin 2 → ℕ) i := by
          intro i; fin_cases i <;> simp [hs0_1, hs1_v]
        have heqT : ∀ j : Fin 2, t j = (![1, 1] : Fin 2 → ℕ) j := by
          intro j; fin_cases j <;> simp [ht0_1, ht1_v]
        exact ⟨(doubleStarCommIso 1 2).trans ((doubleStarIsoDoubleNestedGraph 2 1).trans
          ((doubleNestedGraphCongrIso rfl heqS heqT).symm.trans
            ((sumBotEqZeroIso _ hk0).symm.trans eDNG.symm)))⟩
/-- The $5$-vertex double star $P_2(2, 1)$ is determined by its spectrum. -/
theorem isDeterminedBySpectrum_doubleStar_two_one :
    (doubleStar 2 1).IsDeterminedBySpectrum :=
  (doubleStarCommIso 1 2).isDeterminedBySpectrum_iff.mp isDeterminedBySpectrum_doubleStar_one_two

/-! ### 3. Five-Block Rank-$2$ Bipartite Graph and Eight Non-DS Families -/

/-- Vertex carrier `(Fin p₁ ⊕ Fin p₃ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)` of `fiveBlockGraph`. -/
abbrev FiveBlockVert (p₁ q₁ p₃ q₂ p₂ : ℕ) : Type :=
  (Fin p₁ ⊕ Fin p₃ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)
/-- The $5$-block rank-$2$ bipartite graph on `(Fin p₁ ⊕ Fin p₃ ⊕ Fin p₂) ⊕ (Fin q₁ ⊕ Fin q₂)`
in which `Fin p₁ ⊕ Fin p₃` is completely joined to `Fin q₁` and `Fin p₃ ⊕ Fin p₂` to `Fin q₂`. -/
def fiveBlockGraph (p₁ q₁ p₃ q₂ p₂ : ℕ) : SimpleGraph (FiveBlockVert p₁ q₁ p₃ q₂ p₂) where
  Adj
    | .inl u, .inr w | .inr w, .inl u => match u, w with
      | .inl _, .inl _ | .inr (.inl _), _ | .inr (.inr _), .inr _ => True
      | .inl _, .inr _ | .inr (.inr _), .inl _ => False
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm | .inl _, .inr _ | .inr _, .inl _ | .inl _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl | .inl _ | .inr _ => id
/-- Definitional expansion of `fiveBlockGraph`. -/
theorem fiveBlockGraph_def (p₁ q₁ p₃ q₂ p₂ : ℕ) :
    (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj = fun x y ↦ match x, y with
      | .inl u, .inr w | .inr w, .inl u => match u, w with
        | .inl _, .inl _ | .inr (.inl _), _ | .inr (.inr _), .inr _ => True
        | .inl _, .inr _ | .inr (.inr _), .inl _ => False
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl
/-- Decidability of adjacency in `fiveBlockGraph`. -/
instance instDecidableRelFiveBlockGraphAdj (p₁ q₁ p₃ q₂ p₂ : ℕ) :
    DecidableRel (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj
  | .inl (.inl _), .inr (.inl _) | .inr (.inl _), .inl (.inl _)
  | .inl (.inr (.inl _)), .inr _ | .inr _, .inl (.inr (.inl _))
  | .inl (.inr (.inr _)), .inr (.inr _) | .inr (.inr _), .inl (.inr (.inr _)) => isTrue trivial
  | .inl (.inl _), .inr (.inr _) | .inr (.inr _), .inl (.inl _)
  | .inl (.inr (.inr _)), .inr (.inl _) | .inr (.inl _), .inl (.inr (.inr _))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id
@[simp] theorem not_fiveBlockGraph_adj_inl_inl {p₁ q₁ p₃ q₂ p₂ : ℕ}
    (u₁ u₂ : Fin p₁ ⊕ Fin p₃ ⊕ Fin p₂) :
    ¬ (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inl u₁) (.inl u₂) := id
@[simp] theorem not_fiveBlockGraph_adj_inr_inr {p₁ q₁ p₃ q₂ p₂ : ℕ} (w₁ w₂ : Fin q₁ ⊕ Fin q₂) :
    ¬ (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inr w₁) (.inr w₂) := id
@[simp] theorem fiveBlockGraph_adj_p1_q1 {p₁ q₁ p₃ q₂ p₂ : ℕ} (i : Fin p₁) (j : Fin q₁) :
    (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inl (.inl i)) (.inr (.inl j)) := trivial
@[simp] theorem not_fiveBlockGraph_adj_p1_q2 {p₁ q₁ p₃ q₂ p₂ : ℕ} (i : Fin p₁) (j : Fin q₂) :
    ¬ (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inl (.inl i)) (.inr (.inr j)) := id
@[simp] theorem fiveBlockGraph_adj_p3_inr {p₁ q₁ p₃ q₂ p₂ : ℕ} (i : Fin p₃) (w : Fin q₁ ⊕ Fin q₂) :
    (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inl (.inr (.inl i))) (.inr w) := trivial
@[simp] theorem not_fiveBlockGraph_adj_p2_q1 {p₁ q₁ p₃ q₂ p₂ : ℕ} (i : Fin p₂) (j : Fin q₁) :
    ¬ (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inl (.inr (.inr i))) (.inr (.inl j)) := id
@[simp] theorem fiveBlockGraph_adj_p2_q2 {p₁ q₁ p₃ q₂ p₂ : ℕ} (i : Fin p₂) (j : Fin q₂) :
    (fiveBlockGraph p₁ q₁ p₃ q₂ p₂).Adj (.inl (.inr (.inr i))) (.inr (.inr j)) := trivial
private def fiveBlockMatU (p₁ p₃ p₂ : ℕ) : Matrix (Fin p₁ ⊕ Fin p₃ ⊕ Fin p₂) (Fin 2) ℚ :=
  fun u c ↦ match u, c with
    | .inl _, 0 | .inr (.inl _), _ | .inr (.inr _), 1 => 1 | .inl _, 1 | .inr (.inr _), 0 => 0
private def fiveBlockMatV (q₁ q₂ : ℕ) : Matrix (Fin 2) (Fin q₁ ⊕ Fin q₂) ℚ :=
  fun c w ↦ match c, w with | 0, .inl _ | 1, .inr _ => 1 | 0, .inr _ | 1, .inl _ => 0
/-- Integer characteristic polynomial of `fiveBlockGraph p₁ q₁ p₃ q₂ p₂` for
$4 \le p_1 + p_3 + p_2 + q_1 + q_2$. -/
theorem charpoly_fiveBlockGraph_int {p₁ q₁ p₃ q₂ p₂ : ℕ} (hN : 4 ≤ p₁ + p₃ + p₂ + q₁ + q₂) :
    ((fiveBlockGraph p₁ q₁ p₃ q₂ p₂).adjMatrix ℤ).charpoly =
      Polynomial.X ^ (p₁ + p₃ + p₂ + q₁ + q₂ - 4) *
        (Polynomial.X ^ 4 -
          Polynomial.C (((p₁ + p₃) * q₁ + (p₂ + p₃) * q₂ : ℕ) : ℤ) * Polynomial.X ^ 2 +
          Polynomial.C ((q₁ * q₂ * (p₁ * p₂ + p₁ * p₃ + p₂ * p₃) : ℕ) : ℤ)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton (0 : ℤ)).infinite_compl.mono fun x hx ↦ ?_)
  have hxQ : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by simpa using hx)
  let L := Fin p₁ ⊕ Fin p₃ ⊕ Fin p₂; let R_idx := Fin q₁ ⊕ Fin q₂
  let D₁ : Matrix L L ℚ := (x : ℚ) • 1; let D₂ : Matrix R_idx R_idx ℚ := (x : ℚ) • 1
  let R₂ : Matrix R_idx R_idx ℚ := (x : ℚ)⁻¹ • 1
  let _ : Invertible D₂ :=
    ⟨R₂, by dsimp [D₂, R₂]; rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        inv_mul_cancel₀ hxQ, one_smul],
      by dsimp [D₂, R₂]; rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        mul_inv_cancel₀ hxQ, one_smul]⟩
  let U : Matrix L (Fin 2) ℚ := fiveBlockMatU p₁ p₃ p₂
  let V : Matrix (Fin 2) R_idx ℚ := fiveBlockMatV q₁ q₂
  let P : ℤ[X] := ((fiveBlockGraph p₁ q₁ p₃ q₂ p₂).adjMatrix ℤ).charpoly
  have hevalQ : ((P.eval x : ℤ) : ℚ) = (Matrix.fromBlocks D₁ (-(U * V)) (-(U * V)ᵀ) D₂).det := by
    have hhom := Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom ℚ) x
    simp only [Polynomial.eval₂_id, RingHom.comp_id, Int.coe_castRingHom] at hhom
    rw [hhom, ← Polynomial.eval_map, charpoly_adjMatrix_int_map, eval_charpoly_eq_det_sub_aux]
    congr 1; ext (u | w) (u' | w')
    · by_cases hu : u = u' <;> [subst hu; skip] <;> simp [D₁, adjMatrix_apply, *]
    · rcases u with a | (b | c) <;> rcases w' with d | e <;>
        simp [U, V, fiveBlockMatU, fiveBlockMatV, Matrix.mul_apply, Fin.sum_univ_two,
          adjMatrix_apply]
    · rcases w with d | e <;> rcases u' with a | (b | c) <;>
        simp [U, V, fiveBlockMatU, fiveBlockMatV, Matrix.mul_apply, Fin.sum_univ_two,
          adjMatrix_apply, fiveBlockGraph_def]
    · by_cases hw : w = w' <;> [subst hw; skip] <;> simp [D₂, adjMatrix_apply, *]
  have hVVt : V * Vᵀ = !![(q₁ : ℚ), 0; 0, (q₂ : ℚ)] := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    fin_cases i <;> fin_cases j <;> simp [V, fiveBlockMatV]
  have hUtU : Uᵀ * U = !![(p₁ : ℚ) + (p₃ : ℚ), (p₃ : ℚ); (p₃ : ℚ), (p₃ : ℚ) + (p₂ : ℚ)] := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    fin_cases i <;> fin_cases j <;> simp [U, fiveBlockMatU]
  have hschur : (-(U * V)) * R₂ * (-(U * V)ᵀ) = (x : ℚ)⁻¹ • ((U * (V * Vᵀ)) * Uᵀ) := by
    dsimp [R₂]
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hfactor : D₁ - (x : ℚ)⁻¹ • ((U * (V * Vᵀ)) * Uᵀ) =
      (x : ℚ) • (1 - (((x : ℚ)⁻¹ * (x : ℚ)⁻¹) • (U * (V * Vᵀ))) * Uᵀ) := by
    ext u u'; simp only [D₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul, smul_eq_mul]
    field_simp [hxQ]
  have hdet2 : ((1 : Matrix (Fin 2) (Fin 2) ℚ) -
      Uᵀ * (((x : ℚ)⁻¹ * (x : ℚ)⁻¹) • (U * (V * Vᵀ)))).det =
      1 - ((x : ℚ)⁻¹ * (x : ℚ)⁻¹) * (((p₁ : ℚ) + p₃) * q₁ + (p₂ + p₃) * q₂) +
        ((x : ℚ)⁻¹ * (x : ℚ)⁻¹) ^ 2 * ((q₁ : ℚ) * q₂ * (p₁ * p₂ + p₁ * p₃ + p₂ * p₃)) := by
    have h2 : (!![(p₁ : ℚ) + (p₃ : ℚ), (p₃ : ℚ); (p₃ : ℚ), (p₃ : ℚ) + (p₂ : ℚ)] *
        !![(q₁ : ℚ), 0; 0, (q₂ : ℚ)]) =
        !![((p₁ : ℚ) + (p₃ : ℚ)) * (q₁ : ℚ), (p₃ : ℚ) * (q₂ : ℚ);
          (p₃ : ℚ) * (q₁ : ℚ), ((p₃ : ℚ) + (p₂ : ℚ)) * (q₂ : ℚ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hUtU, hVVt, h2, Matrix.det_fin_two]; simp; ring
  have hdetQ : (Matrix.fromBlocks D₁ (-(U * V)) (-(U * V)ᵀ) D₂).det =
      (x : ℚ) ^ (p₁ + p₃ + p₂ + q₁ + q₂ - 4) *
        ((x : ℚ) ^ 4 - (((p₁ : ℚ) + p₃) * q₁ + (p₂ + p₃) * q₂) * (x : ℚ) ^ 2 +
          (q₁ : ℚ) * q₂ * (p₁ * p₂ + p₁ * p₃ + p₂ * p₃)) := by
    rw [Matrix.det_fromBlocks₂₂, show D₂.det = (x : ℚ) ^ (q₁ + q₂) by simp [D₂, R_idx],
      show ⅟D₂ = R₂ from rfl, hschur, hfactor, Matrix.det_smul,
      show Fintype.card L = p₁ + p₃ + p₂ by simp [L]; omega,
      Matrix.det_one_sub_mul_comm, hdet2]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN
    have hexp : (x : ℚ) ^ (q₁ + q₂) * (x : ℚ) ^ (p₁ + p₃ + p₂) = (x : ℚ) ^ d * (x : ℚ) ^ 4 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [show p₁ + p₃ + p₂ + q₁ + q₂ - 4 = d by omega, ← mul_assoc, hexp]; field_simp [hxQ]
  apply Int.cast_injective (α := ℚ); rw [hevalQ, hdetQ]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
/-- Cospectrality criterion between $P_2(a, b)$ and `fiveBlockGraph p₁ q₁ p₃ q₂ p₂ ⊕g ⊥`. -/
theorem areCospectral_doubleStar_fiveBlockGraph_sum_bot {a b p₁ q₁ p₃ q₂ p₂ iso : ℕ}
    (hN : 4 ≤ p₁ + p₃ + p₂ + q₁ + q₂) (hcard : p₁ + p₃ + p₂ + q₁ + q₂ + iso = a + b + 2)
    (he : (p₁ + p₃) * q₁ + (p₂ + p₃) * q₂ = a + b + 1)
    (hc : q₁ * q₂ * (p₁ * p₂ + p₁ * p₃ + p₂ * p₃) = a * b) :
    (doubleStar a b).AreCospectral
      (fiveBlockGraph p₁ q₁ p₃ q₂ p₂ ⊕g (⊥ : SimpleGraph (Fin iso))) := by
  rw [areCospectral_iff_charpoly_int, charpoly_doubleStar_factored (by omega),
    charpoly_adjMatrix_sum, charpoly_fiveBlockGraph_int hN, charpoly_bot_fin, he, hc]
  have hexp : (p₁ + p₃ + p₂ + q₁ + q₂ - 4) + iso = a + b - 2 := by omega
  calc Polynomial.X ^ (a + b - 2) *
        (Polynomial.X ^ 4 - Polynomial.C ((a + b + 1 : ℕ) : ℤ) * Polynomial.X ^ 2 +
          Polynomial.C ((a * b : ℕ) : ℤ))
      = Polynomial.X ^ ((p₁ + p₃ + p₂ + q₁ + q₂ - 4) + iso) *
          (Polynomial.X ^ 4 - Polynomial.C ((a + b + 1 : ℕ) : ℤ) * Polynomial.X ^ 2 +
            Polynomial.C ((a * b : ℕ) : ℤ)) := by rw [hexp]
    _ = Polynomial.X ^ (p₁ + p₃ + p₂ + q₁ + q₂ - 4) *
          (Polynomial.X ^ 4 - Polynomial.C ((a + b + 1 : ℕ) : ℤ) * Polynomial.X ^ 2 +
            Polynomial.C ((a * b : ℕ) : ℤ)) * Polynomial.X ^ iso := by rw [pow_add]; ring
/-- Whenever `1 ≤ iso`, `fiveBlockGraph p₁ q₁ p₃ q₂ p₂ ⊕g ⊥` is not isomorphic to $P_2(a, b)$. -/
theorem isEmpty_iso_doubleStar_fiveBlockGraph_sum_bot (a b p₁ q₁ p₃ q₂ p₂ : ℕ) {iso : ℕ}
    (hiso : 1 ≤ iso) :
    IsEmpty (doubleStar a b ≃g (fiveBlockGraph p₁ q₁ p₃ q₂ p₂ ⊕g (⊥ : SimpleGraph (Fin iso)))) :=
  isEmpty_iso_doubleStar_sum_bot _ a b hiso
/-- General non-DS criterion for $P_2(a, b)$ from a matching $5$-block parameter tuple. -/
theorem not_isDeterminedBySpectrum_doubleStar_of_fiveBlock {a b p₁ q₁ p₃ q₂ p₂ iso : ℕ}
    (hN : 4 ≤ p₁ + p₃ + p₂ + q₁ + q₂) (hiso : 1 ≤ iso)
    (hcard : p₁ + p₃ + p₂ + q₁ + q₂ + iso = a + b + 2)
    (he : (p₁ + p₃) * q₁ + (p₂ + p₃) * q₂ = a + b + 1)
    (hc : q₁ * q₂ * (p₁ * p₂ + p₁ * p₃ + p₂ * p₃) = a * b) :
    ¬ (doubleStar a b).IsDeterminedBySpectrum := fun hds ↦
  (isEmpty_iso_doubleStar_fiveBlockGraph_sum_bot a b p₁ q₁ p₃ q₂ p₂ hiso).false
    (hds.nonempty_iso (areCospectral_doubleStar_fiveBlockGraph_sum_bot hN hcard he hc)).some
/-- Non-DS family (i): for every odd $b \ge 3$, $P_2(2, b)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_two_odd {b : ℕ} (hodd : Odd b) (hb : 3 ≤ b) :
    ¬ (doubleStar 2 b).IsDeterminedBySpectrum := by
  obtain ⟨k, rfl⟩ := hodd; exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock
    (p₁ := k) (q₁ := 2) (p₃ := 1) (q₂ := 1) (p₂ := 1) (iso := k)
    (by omega) (by omega) (by omega) (by omega) (by ring)
/-- Sharpness counterexample for non-DS family (i) at $b = 1$: $P_2(2, 1)$ is DS. -/
theorem counterexample_thm23_i : Odd 1 ∧ (doubleStar 2 1).IsDeterminedBySpectrum :=
  ⟨odd_one, isDeterminedBySpectrum_doubleStar_two_one⟩
/-- Non-DS family (ii): for every even $b \in \mathbb{N}$, $P_2(3, b)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_three_even {b : ℕ} (heven : Even b) :
    ¬ (doubleStar 3 b).IsDeterminedBySpectrum := by
  obtain ⟨k, hk⟩ := heven; rcases eq_or_ne k 0 with rfl | hk0
  · subst hk; intro hds
    have h0 := (isDeterminedBySpectrum_doubleStar_zero_iff 3).mp
      ((doubleStarCommIso 3 0).isDeterminedBySpectrum_iff.mp hds)
    exact (by decide : ¬ (3 = 0 ∨ Nat.Prime 4)) h0
  · rw [show b = 2 * k by omega]; exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock
      (p₁ := 1) (q₁ := k) (p₃ := 1) (q₂ := 2) (p₂ := 1) (iso := k)
      (by omega) (by omega) (by omega) (by omega) (by ring)
/-- Non-DS family (iii): for every $b \ge 1$, $P_2(4, b)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_four {b : ℕ} (hb : 1 ≤ b) :
    ¬ (doubleStar 4 b).IsDeterminedBySpectrum := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock (p₁ := 2) (q₁ := 1) (p₃ := 2)
    (q₂ := 1) (p₂ := b') (iso := 1) (by omega) le_rfl (by omega) (by omega) (by ring)
/-- Non-DS family (iv): for every $b \ge 2$, $P_2(8, b)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_eight {b : ℕ} (hb : 2 ≤ b) :
    ¬ (doubleStar 8 b).IsDeterminedBySpectrum := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
  exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock (p₁ := 2) (q₁ := 2) (p₃ := 2)
    (q₂ := 1) (p₂ := b') (iso := 4) (by omega) (by decide) (by omega) (by omega) (by ring)
/-- Non-DS family (v): for every $b \ge 2$, $P_2(9, b)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_nine {b : ℕ} (hb : 2 ≤ b) :
    ¬ (doubleStar 9 b).IsDeterminedBySpectrum := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock (p₁ := 6) (q₁ := 1) (p₃ := 3)
    (q₂ := 1) (p₂ := b') (iso := 2) (by omega) (by decide) (by omega) (by omega) (by ring)
/-- Non-DS family (vi): for every $n \ge 2$, $P_2(2n - 1, n)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ (doubleStar (2 * n - 1) n).IsDeterminedBySpectrum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
  exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock (p₁ := 1) (q₁ := 1 + m) (p₃ := 1)
    (q₂ := 1) (p₂ := m) (iso := m) (by omega) (by omega) (by omega) (by omega)
    (by rw [show 2 * (1 + m) - 1 = 2 * m + 1 by omega]; ring)
/-- Sharpness counterexample for non-DS family (vi) at $n = 1$: $P_2(1, 1)$ is DS. -/
theorem counterexample_thm23_vi : (doubleStar (2 * 1 - 1) 1).IsDeterminedBySpectrum :=
  isDeterminedBySpectrum_doubleStar_one_one
/-- Non-DS family (vii): for every $r \ge 2$, $P_2(2r, r - 1)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_two_mul_sub_one_right {r : ℕ} (hr : 2 ≤ r) :
    ¬ (doubleStar (2 * r) (r - 1)).IsDeterminedBySpectrum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r); rw [Nat.add_sub_cancel_left]
  exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock (p₁ := 0) (q₁ := 1 + m) (p₃ := 1)
    (q₂ := 2) (p₂ := m) (iso := m) (by omega) (by omega) (by omega) (by omega) (by ring)
/-- Sharpness counterexample for non-DS family (vii) at $r = 1$: $P_2(2, 0)$ is DS. -/
theorem counterexample_thm23_vii : (doubleStar (2 * 1) (1 - 1)).IsDeterminedBySpectrum :=
  (doubleStarCommIso 2 0).isDeterminedBySpectrum_iff.mpr
    ((isDeterminedBySpectrum_doubleStar_zero_iff 2).mpr (Or.inr Nat.prime_three))
/-- Non-DS family (viii): for every $m \ge 2$, $P_2(2m, m + 1)$ is not DS. -/
theorem not_isDeterminedBySpectrum_doubleStar_two_mul_succ {m : ℕ} (hm : 2 ≤ m) :
    ¬ (doubleStar (2 * m) (m + 1)).IsDeterminedBySpectrum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  exact not_isDeterminedBySpectrum_doubleStar_of_fiveBlock (p₁ := 1 + k + 1) (q₁ := 2) (p₃ := 0)
    (q₂ := 1) (p₂ := 1 + k) (iso := k) (by omega) (by omega) (by omega) (by omega) (by ring)

/-! ### 4. Even Double Stars $P_2(1, 2k)$ and Graphs $A_a$, $B_a$ -/

/-- The graph $A_a$ on `Fin 2 ⊕ Fin a ⊕ Fin 2`, obtained from $K_{2, a}$ between `Fin 2` and
`Fin a` by attaching two pendant vertices in the right `Fin 2` to `.inl 1`. -/
def graphA (a : ℕ) : SimpleGraph (Fin 2 ⊕ Fin a ⊕ Fin 2) where
  Adj
    | .inl i, .inr w | .inr w, .inl i => match w with | .inl _ => True | .inr _ => i = 1
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm | .inl _, .inr _ | .inr _, .inl _ | .inl _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl | .inl _ | .inr _ => id
/-- Definitional expansion of `graphA`. -/
theorem graphA_def (a : ℕ) :
    (graphA a).Adj = fun x y ↦ match x, y with
      | .inl i, .inr w | .inr w, .inl i => match w with | .inl _ => True | .inr _ => i = 1
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl
/-- Decidability of adjacency in `graphA a`. -/
instance instDecidableRelGraphAAdj (a : ℕ) : DecidableRel (graphA a).Adj
  | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => isTrue trivial
  | .inl i, .inr (.inr _) | .inr (.inr _), .inl i => inferInstanceAs (Decidable (i = 1))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id
@[simp] theorem graphA_adj_inl_inr_inl {a : ℕ} (i : Fin 2) (j : Fin a) :
    (graphA a).Adj (.inl i) (.inr (.inl j)) := trivial
@[simp] theorem graphA_adj_inr_inl_inl {a : ℕ} (j : Fin a) (i : Fin 2) :
    (graphA a).Adj (.inr (.inl j)) (.inl i) := trivial
@[simp, grind =] theorem graphA_adj_inl_inr_inr {a : ℕ} (i l : Fin 2) :
    (graphA a).Adj (.inl i) (.inr (.inr l)) ↔ i = 1 := Iff.rfl
@[simp, grind =] theorem graphA_adj_inr_inr_inl {a : ℕ} (l i : Fin 2) :
    (graphA a).Adj (.inr (.inr l)) (.inl i) ↔ i = 1 := Iff.rfl
@[simp] theorem not_graphA_adj_inl_inl {a : ℕ} (i₁ i₂ : Fin 2) :
    ¬ (graphA a).Adj (.inl i₁) (.inl i₂) := id
@[simp] theorem not_graphA_adj_inr_inr {a : ℕ} (w₁ w₂ : Fin a ⊕ Fin 2) :
    ¬ (graphA a).Adj (.inr w₁) (.inr w₂) := id
private def graphAToFB (a : ℕ) : Fin 2 ⊕ Fin a ⊕ Fin 2 → FiveBlockVert 1 a 1 2 0
  | .inl 0 => .inl (.inl 0) | .inl 1 => .inl (.inr (.inl 0)) | .inr w => .inr w
private lemma graphA_map_rel_aux (a : ℕ) : ∀ x y : Fin 2 ⊕ Fin a ⊕ Fin 2,
    (fiveBlockGraph 1 a 1 2 0).Adj (graphAToFB a x) (graphAToFB a y) ↔ (graphA a).Adj x y
  | .inl 0, .inl 0 | .inl 0, .inl 1 | .inl 1, .inl 0 | .inl 1, .inl 1 | .inr _, .inr _ => by
    simp [graphAToFB]
  | .inl 0, .inr (.inl _) | .inl 1, .inr (.inl _)
  | .inl 0, .inr (.inr _) | .inl 1, .inr (.inr _) => by simp [graphAToFB]
  | .inr (.inl _), .inl 0 | .inr (.inl _), .inl 1
  | .inr (.inr _), .inl 0 | .inr (.inr _), .inl 1 => by simp [graphAToFB, fiveBlockGraph_def]
/-- Explicit isomorphism identifying `graphA a` with `fiveBlockGraph 1 a 1 2 0`. -/
def graphAIsoFiveBlock (a : ℕ) : graphA a ≃g fiveBlockGraph 1 a 1 2 0 where
  toFun | .inl 0 => .inl (.inl 0) | .inl 1 => .inl (.inr (.inl 0)) | .inr w => .inr w
  invFun
    | .inl (.inl _) => .inl 0 | .inl (.inr (.inl _)) => .inl 1
    | .inl (.inr (.inr z)) => z.elim0 | .inr w => .inr w
  left_inv | .inl 0 | .inl 1 | .inr _ => rfl
  right_inv
    | .inl (.inl u) => by rw [Subsingleton.elim u 0]
    | .inl (.inr (.inl u)) => by rw [Subsingleton.elim u 0]
    | .inl (.inr (.inr z)) => z.elim0 | .inr _ => rfl
  map_rel_iff' {x y} := by exact graphA_map_rel_aux a x y
@[simp] theorem graphAIsoFiveBlock_apply_inl_zero (a : ℕ) :
    graphAIsoFiveBlock a (.inl 0) = .inl (.inl 0) := rfl
@[simp] theorem graphAIsoFiveBlock_apply_inl_one (a : ℕ) :
    graphAIsoFiveBlock a (.inl 1) = .inl (.inr (.inl 0)) := rfl
@[simp] theorem graphAIsoFiveBlock_apply_inr (a : ℕ) (w : Fin a ⊕ Fin 2) :
    graphAIsoFiveBlock a (.inr w) = .inr w := rfl
/-- Monic adjacency characteristic polynomial of `graphA a`:
$X^{a + 4} - (2a + 2) X^{a + 2} + 2a X^a$. -/
theorem charpoly_graphA {R : Type*} [CommRing R] (a : ℕ) :
    ((graphA a).adjMatrix R).charpoly =
      Polynomial.X ^ (a + 4) - Polynomial.C ((2 * a + 2 : ℕ) : R) * Polynomial.X ^ (a + 2) +
        Polynomial.C ((2 * a : ℕ) : R) * Polynomial.X ^ a := by
  rw [← charpoly_adjMatrix_int_map, (graphAIsoFiveBlock a).charpoly_adjMatrix_eq ℤ,
    charpoly_fiveBlockGraph_int (by omega)]
  simp only [show 1 + 1 + 0 + a + 2 - 4 = a by omega,
    show (1 + 1) * a + (0 + 1) * 2 = 2 * a + 2 by ring,
    show a * 2 * (1 * 0 + 1 * 1 + 0 * 1) = 2 * a by ring,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, pow_add]; ring
/-- Whenever $1 \le a$, no vertex of `graphA a` is isolated. -/
theorem not_isIsolated_graphA {a : ℕ} (ha : 1 ≤ a) (x : Fin 2 ⊕ Fin a ⊕ Fin 2) :
    ¬ (graphA a).IsIsolated x := by
  rcases x with i | (j | l)
  · exact (graphA_adj_inl_inr_inl i ⟨0, ha⟩).not_isIsolated_left
  · exact (graphA_adj_inr_inl_inl j 0).not_isIsolated_left
  · exact ((graphA_adj_inr_inr_inl l 1).mpr rfl).not_isIsolated_left
/-- Whenever $1 \le a$, `graphA a` is connected. -/
theorem connected_graphA {a : ℕ} (ha : 1 ≤ a) : (graphA a).Connected := by
  have hr : ∀ x : Fin 2 ⊕ Fin a ⊕ Fin 2, (graphA a).Reachable x (.inl 1)
    | .inl i => by
      fin_cases i <;> [exact (graphA_adj_inl_inr_inl 0 ⟨0, ha⟩).reachable.trans
        (graphA_adj_inr_inl_inl ⟨0, ha⟩ 1).reachable; exact .refl _]
    | .inr (.inl j) => (graphA_adj_inr_inl_inl j 1).reachable
    | .inr (.inr l) => ((graphA_adj_inr_inr_inl l 1).mpr rfl).reachable
  exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩
/-- The graph $B_a$ on `Fin 1 ⊕ Fin 4 ⊕ Fin a`, obtained from $K_{4, a}$ between `Fin 4` and
`Fin a` by adding a vertex `.inl 0` adjacent to `.inr (.inl 2)` and `.inr (.inl 3)`. -/
def graphB (a : ℕ) : SimpleGraph (Fin 1 ⊕ Fin 4 ⊕ Fin a) where
  Adj
    | .inl _, .inr (.inl k) | .inr (.inl k), .inl _ => k = 2 ∨ k = 3
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm.symm
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => id
    | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
    | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => id
  loopless.irrefl | .inl _ | .inr (.inl _) | .inr (.inr _) => id
/-- Definitional expansion of `graphB`. -/
theorem graphB_def (a : ℕ) :
    (graphB a).Adj = fun x y ↦ match x, y with
      | .inl _, .inr (.inl k) | .inr (.inl k), .inl _ => k = 2 ∨ k = 3
      | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := rfl
/-- Decidability of adjacency in `graphB a`. -/
instance instDecidableRelGraphBAdj (a : ℕ) : DecidableRel (graphB a).Adj
  | .inl _, .inr (.inl k) | .inr (.inl k), .inl _ => inferInstanceAs (Decidable (k = 2 ∨ k = 3))
  | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => isTrue trivial
  | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
  | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) => isFalse id
@[simp, grind =] theorem graphB_adj_inl_inr_inl {a : ℕ} (u : Fin 1) (k : Fin 4) :
    (graphB a).Adj (.inl u) (.inr (.inl k)) ↔ k = 2 ∨ k = 3 := Iff.rfl
@[simp, grind =] theorem graphB_adj_inr_inl_inl {a : ℕ} (k : Fin 4) (u : Fin 1) :
    (graphB a).Adj (.inr (.inl k)) (.inl u) ↔ k = 2 ∨ k = 3 := Iff.rfl
@[simp] theorem graphB_adj_inr_inl_inr_inr {a : ℕ} (k : Fin 4) (j : Fin a) :
    (graphB a).Adj (.inr (.inl k)) (.inr (.inr j)) := trivial
@[simp] theorem graphB_adj_inr_inr_inr_inl {a : ℕ} (j : Fin a) (k : Fin 4) :
    (graphB a).Adj (.inr (.inr j)) (.inr (.inl k)) := trivial
@[simp] theorem not_graphB_adj_inl_inl {a : ℕ} (u₁ u₂ : Fin 1) :
    ¬ (graphB a).Adj (.inl u₁) (.inl u₂) := id
@[simp] theorem not_graphB_adj_inl_inr_inr {a : ℕ} (u : Fin 1) (j : Fin a) :
    ¬ (graphB a).Adj (.inl u) (.inr (.inr j)) := id
@[simp] theorem not_graphB_adj_inr_inr_inl {a : ℕ} (j : Fin a) (u : Fin 1) :
    ¬ (graphB a).Adj (.inr (.inr j)) (.inl u) := id
@[simp] theorem not_graphB_adj_inr_inl_inr_inl {a : ℕ} (k₁ k₂ : Fin 4) :
    ¬ (graphB a).Adj (.inr (.inl k₁)) (.inr (.inl k₂)) := id
@[simp] theorem not_graphB_adj_inr_inr_inr_inr {a : ℕ} (j₁ j₂ : Fin a) :
    ¬ (graphB a).Adj (.inr (.inr j₁)) (.inr (.inr j₂)) := id
private def graphBToFB (a : ℕ) : Fin 1 ⊕ Fin 4 ⊕ Fin a → FiveBlockVert 2 a 2 1 0
  | .inl _ => .inr (.inr 0) | .inr (.inl 0) => .inl (.inl 0) | .inr (.inl 1) => .inl (.inl 1)
  | .inr (.inl 2) => .inl (.inr (.inl 0)) | .inr (.inl 3) => .inl (.inr (.inl 1))
  | .inr (.inr j) => .inr (.inl j)
private lemma graphB_map_rel_aux (a : ℕ) : ∀ x y : Fin 1 ⊕ Fin 4 ⊕ Fin a,
    (fiveBlockGraph 2 a 2 1 0).Adj (graphBToFB a x) (graphBToFB a y) ↔ (graphB a).Adj x y
  | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
  | .inr (.inr _), .inr (.inr _) => by simp [graphBToFB]
  | .inl _, .inr (.inl 0) | .inl _, .inr (.inl 1) | .inl _, .inr (.inl 2) | .inl _, .inr (.inl 3)
  | .inr (.inr _), .inr (.inl 0) | .inr (.inr _), .inr (.inl 1)
  | .inr (.inr _), .inr (.inl 2) | .inr (.inr _), .inr (.inl 3) => by
    simp [graphBToFB, fiveBlockGraph_def]
  | .inr (.inl 0), .inl _ | .inr (.inl 1), .inl _ | .inr (.inl 2), .inl _ | .inr (.inl 3), .inl _
  | .inr (.inl 0), .inr (.inr _) | .inr (.inl 1), .inr (.inr _)
  | .inr (.inl 2), .inr (.inr _) | .inr (.inl 3), .inr (.inr _) => by simp [graphBToFB]
  | .inr (.inl 0), .inr (.inl k') | .inr (.inl 1), .inr (.inl k')
  | .inr (.inl 2), .inr (.inl k') | .inr (.inl 3), .inr (.inl k') => by
    fin_cases k' <;> simp [graphBToFB]
/-- Explicit isomorphism identifying `graphB a` with `fiveBlockGraph 2 a 2 1 0`. -/
def graphBIsoFiveBlock (a : ℕ) : graphB a ≃g fiveBlockGraph 2 a 2 1 0 where
  toFun
    | .inl _ => .inr (.inr 0) | .inr (.inl 0) => .inl (.inl 0) | .inr (.inl 1) => .inl (.inl 1)
    | .inr (.inl 2) => .inl (.inr (.inl 0)) | .inr (.inl 3) => .inl (.inr (.inl 1))
    | .inr (.inr j) => .inr (.inl j)
  invFun
    | .inl (.inl 0) => .inr (.inl 0) | .inl (.inl 1) => .inr (.inl 1)
    | .inl (.inr (.inl 0)) => .inr (.inl 2) | .inl (.inr (.inl 1)) => .inr (.inl 3)
    | .inl (.inr (.inr z)) => z.elim0 | .inr (.inl j) => .inr (.inr j) | .inr (.inr _) => .inl 0
  left_inv
    | .inl u => by fin_cases u; rfl
    | .inr (.inl k) => by fin_cases k <;> rfl
    | .inr (.inr _) => rfl
  right_inv
    | .inl (.inl i) => by fin_cases i <;> rfl
    | .inl (.inr (.inl i)) => by fin_cases i <;> rfl
    | .inl (.inr (.inr z)) => z.elim0 | .inr (.inl _) => rfl
    | .inr (.inr u) => by fin_cases u; rfl
  map_rel_iff' {x y} := by exact graphB_map_rel_aux a x y
@[simp] theorem graphBIsoFiveBlock_apply_inl (a : ℕ) :
    graphBIsoFiveBlock a (.inl 0) = .inr (.inr 0) := rfl
@[simp] theorem graphBIsoFiveBlock_apply_inr_inr (a : ℕ) (j : Fin a) :
    graphBIsoFiveBlock a (.inr (.inr j)) = .inr (.inl j) := rfl
/-- Monic adjacency characteristic polynomial of `graphB a`:
$X^{a + 5} - (4a + 2) X^{a + 3} + 4a X^{a + 1}$. -/
theorem charpoly_graphB {R : Type*} [CommRing R] (a : ℕ) :
    ((graphB a).adjMatrix R).charpoly =
      Polynomial.X ^ (a + 5) - Polynomial.C ((4 * a + 2 : ℕ) : R) * Polynomial.X ^ (a + 3) +
        Polynomial.C ((4 * a : ℕ) : R) * Polynomial.X ^ (a + 1) := by
  rw [← charpoly_adjMatrix_int_map, (graphBIsoFiveBlock a).charpoly_adjMatrix_eq ℤ,
    charpoly_fiveBlockGraph_int (by omega)]
  simp only [show 2 + 2 + 0 + a + 1 - 4 = a + 1 by omega,
    show (2 + 2) * a + (0 + 2) * 1 = 4 * a + 2 by ring,
    show a * 1 * (2 * 0 + 2 * 2 + 0 * 2) = 4 * a by ring,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, pow_add]; ring
/-- Whenever $1 \le a$, no vertex of `graphB a` is isolated. -/
theorem not_isIsolated_graphB {a : ℕ} (ha : 1 ≤ a) (x : Fin 1 ⊕ Fin 4 ⊕ Fin a) :
    ¬ (graphB a).IsIsolated x := by
  rcases x with u | (k | j)
  · exact ((graphB_adj_inl_inr_inl u 2).mpr (Or.inl rfl)).not_isIsolated_left
  · exact (graphB_adj_inr_inl_inr_inr k ⟨0, ha⟩).not_isIsolated_left
  · exact (graphB_adj_inr_inr_inr_inl j 0).not_isIsolated_left
/-- Whenever $1 \le a$, `graphB a` is connected. -/
theorem connected_graphB {a : ℕ} (ha : 1 ≤ a) : (graphB a).Connected := by
  have hr : ∀ x : Fin 1 ⊕ Fin 4 ⊕ Fin a, (graphB a).Reachable x (.inr (.inl 2))
    | .inl u => ((graphB_adj_inl_inr_inl u 2).mpr (Or.inl rfl)).reachable
    | .inr (.inl k) => (graphB_adj_inr_inl_inr_inr k ⟨0, ha⟩).reachable.trans
        (graphB_adj_inr_inr_inr_inl ⟨0, ha⟩ 2).reachable
    | .inr (.inr j) => (graphB_adj_inr_inr_inr_inl j 2).reachable
  exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩
/-- For every $a \ge 1$, $P_2(1, 2a)$ is cospectral to $A_a + (a - 1) K_1$. -/
theorem areCospectral_doubleStar_one_even_graphA_sum_bot {a : ℕ} (ha : 1 ≤ a) :
    (doubleStar 1 (2 * a)).AreCospectral (graphA a ⊕g (⊥ : SimpleGraph (Fin (a - 1)))) := by
  rw [areCospectral_iff_charpoly_int, charpoly_doubleStar, charpoly_adjMatrix_sum,
    charpoly_graphA, charpoly_bot_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left, show 1 + 2 * (1 + m) + 2 = 2 * m + 5 by omega,
    show 1 + 2 * (1 + m) + 1 = 2 * (1 + m) + 2 by omega,
    show 1 + 2 * (1 + m) - 2 = 2 * m + 1 by omega, show 1 + 2 * (1 + m) = 2 * m + 3 by omega,
    show 1 * (2 * (1 + m)) = 2 * (1 + m) by omega, show 1 + m + 4 = m + 5 by omega,
    show 1 + m + 2 = m + 3 by omega]; simp only [pow_add]; ring
/-- For every $k > 1$, the even double star $P_2(1, 2k)$ is not determined by its spectrum. -/
theorem not_isDeterminedBySpectrum_doubleStar_one_even {k : ℕ} (hk : 1 < k) :
    ¬ (doubleStar 1 (2 * k)).IsDeterminedBySpectrum := fun hds ↦
  (isEmpty_iso_doubleStar_sum_bot (graphA k) 1 (2 * k) (by omega : 1 ≤ k - 1)).false
    (hds.nonempty_iso (areCospectral_doubleStar_one_even_graphA_sum_bot (by omega))).some
/-- For every $a \ge 1$, $P_2(1, 4a)$ is cospectral to $B_a + (3a - 2) K_1$. -/
theorem areCospectral_doubleStar_one_four_mul_graphB_sum_bot {a : ℕ} (ha : 1 ≤ a) :
    (doubleStar 1 (4 * a)).AreCospectral (graphB a ⊕g (⊥ : SimpleGraph (Fin (3 * a - 2)))) := by
  rw [areCospectral_iff_charpoly_int, charpoly_doubleStar, charpoly_adjMatrix_sum,
    charpoly_graphB, charpoly_bot_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 3 * (1 + m) - 2 = 3 * m + 1 by omega, show 1 + 4 * (1 + m) + 2 = 4 * m + 7 by omega,
    show 1 + 4 * (1 + m) + 1 = 4 * (1 + m) + 2 by omega,
    show 1 + 4 * (1 + m) - 2 = 4 * m + 3 by omega, show 1 + 4 * (1 + m) = 4 * m + 5 by omega,
    show 1 * (4 * (1 + m)) = 4 * (1 + m) by omega, show 1 + m + 5 = m + 6 by omega,
    show 1 + m + 3 = m + 4 by omega, show 1 + m + 1 = m + 2 by omega]; simp only [pow_add]; ring
private def graphATwoToB1 : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → Fin 1 ⊕ Fin 4 ⊕ Fin 1
  | .inl 0 => .inl 0 | .inl 1 => .inr (.inr 0)
  | .inr (.inl 0) => .inr (.inl 2) | .inr (.inl 1) => .inr (.inl 3)
  | .inr (.inr 0) => .inr (.inl 0) | .inr (.inr 1) => .inr (.inl 1)
private lemma graphATwo_map_rel_aux (x y : Fin 2 ⊕ Fin 2 ⊕ Fin 2) :
    (graphB 1).Adj (graphATwoToB1 x) (graphATwoToB1 y) ↔ (graphA 2).Adj x y := by
  revert x y; decide
/-- Explicit graph isomorphism $A_2 \cong B_1$ at $k = 2$ ($P_2(1, 4)$). -/
def graphATwoIsoGraphBOne : graphA 2 ≃g graphB 1 where
  toFun
    | .inl 0 => .inl 0 | .inl 1 => .inr (.inr 0)
    | .inr (.inl 0) => .inr (.inl 2) | .inr (.inl 1) => .inr (.inl 3)
    | .inr (.inr 0) => .inr (.inl 0) | .inr (.inr 1) => .inr (.inl 1)
  invFun
    | .inl _ => .inl 0 | .inr (.inl 0) => .inr (.inr 0) | .inr (.inl 1) => .inr (.inr 1)
    | .inr (.inl 2) => .inr (.inl 0) | .inr (.inl 3) => .inr (.inl 1) | .inr (.inr _) => .inl 1
  left_inv := by rintro (i | (j | l)) <;> [fin_cases i; fin_cases j; fin_cases l] <;> rfl
  right_inv := by rintro (u | (k | j)) <;> [fin_cases u; fin_cases k; fin_cases j] <;> rfl
  map_rel_iff' {x y} := by exact graphATwo_map_rel_aux x y
/-- At $k = 2$ ($P_2(1, 4)$), $A_2 + K_1$ and $B_1 + K_1$ are isomorphic. -/
def graphATwoSumBotIsoGraphBOneSumBot :
    (graphA 2 ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g (graphB 1 ⊕g (⊥ : SimpleGraph (Fin 1))) :=
  Iso.sumCongr graphATwoIsoGraphBOne Iso.refl
private lemma not_adj_sum_bot_inr {V : Type*} {G : SimpleGraph V} {m : ℕ} (i : Fin m)
    (w : V ⊕ Fin m) : ¬ (G ⊕g (⊥ : SimpleGraph (Fin m))).Adj (.inr i) w := by
  rcases w with u | l <;> [exact fun h ↦ not_adj_sum_inl_inr u i h.symm; exact sum_adj_inr.mp]
/-- For every even $k > 2$, $A_k + (k - 1) K_1$ and $B_{k / 2} + (3 (k / 2) - 2) K_1$ are two
non-isomorphic cospectral mates of $P_2(1, 2k)$. -/
theorem exists_two_mates_doubleStar_one_even_of_two_lt {k : ℕ} (hk : 2 < k) (heven : Even k) :
    (doubleStar 1 (2 * k)).AreCospectral (graphA k ⊕g (⊥ : SimpleGraph (Fin (k - 1)))) ∧
      (doubleStar 1 (2 * k)).AreCospectral
        (graphB (k / 2) ⊕g (⊥ : SimpleGraph (Fin (3 * (k / 2) - 2)))) ∧
      IsEmpty (doubleStar 1 (2 * k) ≃g (graphA k ⊕g (⊥ : SimpleGraph (Fin (k - 1))))) ∧
      IsEmpty (doubleStar 1 (2 * k) ≃g
        (graphB (k / 2) ⊕g (⊥ : SimpleGraph (Fin (3 * (k / 2) - 2))))) ∧
      IsEmpty ((graphA k ⊕g (⊥ : SimpleGraph (Fin (k - 1)))) ≃g
        (graphB (k / 2) ⊕g (⊥ : SimpleGraph (Fin (3 * (k / 2) - 2))))) := by
  obtain ⟨a, ha_eq⟩ := heven; have h2k : 2 * k = 4 * (k / 2) := by omega
  refine ⟨areCospectral_doubleStar_one_even_graphA_sum_bot (by omega),
    h2k ▸ areCospectral_doubleStar_one_four_mul_graphB_sum_bot (by omega),
    isEmpty_iso_doubleStar_sum_bot _ 1 (2 * k) (by omega),
    isEmpty_iso_doubleStar_sum_bot _ 1 (2 * k) (by omega), ⟨fun e ↦ ?_⟩⟩
  let S_A : Finset ((Fin 2 ⊕ Fin k ⊕ Fin 2) ⊕ Fin (k - 1)) :=
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let S_B : Finset ((Fin 1 ⊕ Fin 4 ⊕ Fin (k / 2)) ⊕ Fin (3 * (k / 2) - 2)) :=
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hbij : S_A.card = S_B.card := Finset.card_bij (fun v _ ↦ e v)
    (fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩; rcases hx : e (.inr i) with x | j
      · obtain ⟨y, hy⟩ := exists_adj_iff_not_isIsolated.mpr
          (not_isIsolated_graphB (by omega : 1 ≤ k / 2) x)
        have hadj : (graphB (k / 2) ⊕g (⊥ : SimpleGraph (Fin (3 * (k / 2) - 2)))).Adj
            (e (.inr i)) (e (e.symm (.inl y))) := by
          rw [e.apply_symm_apply, hx]; exact sum_adj_inl.mpr hy
        exact False.elim (not_adj_sum_bot_inr i _ (e.map_adj_iff.mp hadj))
      · exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ by
      rcases Finset.mem_map.mp hw with ⟨j, _, rfl⟩; rcases hx : e.symm (.inr j) with x | i
      · obtain ⟨y, hy⟩ := exists_adj_iff_not_isIsolated.mpr
          (not_isIsolated_graphA (by omega : 1 ≤ k) x)
        have hadj : (graphA k ⊕g (⊥ : SimpleGraph (Fin (k - 1)))).Adj
            (e.symm (.inr j)) (e.symm (e (.inl y))) := by
          rw [e.symm_apply_apply, hx]; exact sum_adj_inl.mpr hy
        exact False.elim (not_adj_sum_bot_inr j _ (e.symm.map_adj_iff.mp hadj))
      · refine ⟨.inr i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
        simpa using (congrArg e hx).symm.trans (e.apply_symm_apply (.inr j)))
  simp only [S_A, S_B, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hbij; omega

end Papers.arxiv_2506_06934

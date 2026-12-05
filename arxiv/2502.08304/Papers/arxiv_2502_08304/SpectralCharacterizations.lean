module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sopan Bansode, Sharad Barde, Ganesh Mundhe,
   "On Euler-Sombor Energy of Graphs", arXiv:2502.08304v1, https://arxiv.org/abs/2502.08304v1.
   Original paper copyright (c) 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import Papers.arxiv_2502_08304.Defs
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Papers.arxiv_2502_08304.DistinctEigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Characterizations of Complete and Complete Bipartite Graphs

This module formalizes the spectral characterizations of complete graphs $K_n$ (two distinct
Euler-Sombor eigenvalues) and complete bipartite graphs $K_{m,n}$ (three distinct Euler-Sombor
eigenvalues among connected bipartite graphs), together with bipartite spectral symmetry, from
Section 3 of Sopan Bansode, Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs*
(`arXiv:2502.08304v1`).

## Main declarations

* **Complete-graph characterization (Theorem 3.10)**:
  `Papers.arxiv_2502_08304.card_distinctEsEigenvalues_eq_two_iff_eq_top`.
* **Bipartite spectral symmetry (Lemma 3.11)**:
  `Papers.arxiv_2502_08304.esMatrix_conj_diagonal_eq_neg`,
  `Papers.arxiv_2502_08304.IsBipartite.esEigenvalues_rev`,
  `Papers.arxiv_2502_08304.IsBipartite.rootMultiplicity_esMatrix_neg`,
  `Papers.arxiv_2502_08304.IsBipartite.adjEigenvalues_rev`,
  `Papers.arxiv_2502_08304.IsBipartite.rootMultiplicity_adjMatrix_neg`.
* **Complete-bipartite characterization (Theorem 3.12)**:
  `Papers.arxiv_2502_08304.card_distinctEsEigenvalues_eq_three_iff_isCompleteBipartite`.

## Source correspondence

* `main.tex`, Section 3 (lines 239–276, Theorem 3.10, Lemma 3.11,
  and Theorem 3.12).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private spectral helpers -/

private lemma eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hAs : A.IsSymm) (hAnn : ∀ i j, 0 ≤ A i j)
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i) {r : ℝ} (hAx : A *ᵥ x = r • x) :
    (isHermitian_iff_isSymm.mpr hAs).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = r := by
  rw [← hAs.maxEigenvalue_eq_eigenvalues₀_zero,
    ← hAs.realSpectralRadius_eq_maxEigenvalue_of_nonneg hAnn,
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hAnn hx_pos hAx]

private lemma roots_charpoly_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hH : A.IsHermitian) :
    A.charpoly.roots = Multiset.map hH.eigenvalues₀ Finset.univ.val := by
  have hchar : A.charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hH.eigenvalues₀ i)) := by
    rw [hH.charpoly_eq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun i ↦ by
        rw [hH.eigenvalues_apply_equivOfCardEq]).symm
  have hmap : Multiset.map (fun i : Fin (Fintype.card V) ↦
      Polynomial.X - Polynomial.C (hH.eigenvalues₀ i)) Finset.univ.val =
      (Finset.univ.val.map hH.eigenvalues₀).map fun r : ℝ ↦ Polynomial.X - Polynomial.C r := by
    rw [Multiset.map_map]; rfl
  rw [hchar, Finset.prod_eq_multiset_prod, hmap, Polynomial.roots_multiset_prod_X_sub_C]

private lemma ratio_sqrt_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (1 / Real.sqrt (2 * y)) = Real.sqrt (x * y) * (1 / Real.sqrt (2 * x)) := by
  simpa only [mul_one_div] using (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp [hx.ne', hy.ne'])

private lemma esMatrix_eq_top_props {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G = ⊤) (hn : 3 ≤ Fintype.card V) :
    let n : ℕ := Fintype.card V
    let c : ℝ := ((n - 1 : ℕ) : ℝ) * Real.sqrt 3
    let ν₁ : ℝ := ((n - 1 : ℕ) : ℝ) * c
    let y : V → ℝ := fun _ ↦ 1 / Real.sqrt (n : ℝ)
    0 < c ∧ (∀ i, 0 < y i) ∧ y ⬝ᵥ y = 1 ∧ esMatrix G *ᵥ y = ν₁ • y ∧
      esEigenvalues G ⟨0, Fintype.card_pos⟩ = ν₁ ∧
      esMatrix G - (-c) • (1 : Matrix V V ℝ) = (ν₁ - (-c)) • Matrix.vecMulVec y y := by
  intro n c ν₁ y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < c :=
    mul_pos (by exact_mod_cast (by omega : 0 < n - 1)) (Real.sqrt_pos.mpr (by norm_num))
  have hy_pos : ∀ i, 0 < y i := fun _ ↦ by positivity
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hy_unit : y ⬝ᵥ y = 1 := by
    simp only [dotProduct, y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [one_div_mul_one_div, ← sq, hsq, mul_one_div, div_self hn_pos.ne']
  have hreg : G.IsRegularOfDegree (n - 1) := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset v = Finset.univ.erase v from by
      ext u; simp [G.mem_neighborFinset, hG, ne_comm], Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hes : esMatrix G = c • G.adjMatrix ℝ := esMatrix_of_isRegularOfDegree hreg
  have hMy : esMatrix G *ᵥ y = ν₁ • y := by
    rw [hes, Matrix.smul_mulVec]; ext u
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, adjMatrix_apply, hG,
      top_adj, ite_mul, zero_mul, one_mul]
    have hconst : (∑ v : V, if u ≠ v then y v else 0) = ∑ _v ∈ Finset.univ.erase u, y u := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext v; simp [ne_comm]) fun _ _ ↦ rfl
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, nsmul_eq_mul]; dsimp [ν₁, c]; ring
  have hν₁ : esEigenvalues G ⟨0, Fintype.card_pos⟩ = ν₁ := by
    rw [esEigenvalues_eq_eigenvalues₀]
    exact eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul (isSymm_esMatrix G)
      (esMatrix_nonneg G) hy_pos hMy
  have hmat : esMatrix G - (-c) • (1 : Matrix V V ℝ) = (ν₁ - (-c)) • Matrix.vecMulVec y y := by
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega)
    have hcoeff : ν₁ - (-c) = (n : ℝ) * c := by dsimp [ν₁]; nlinarith
    rw [hcoeff]; ext u v
    simp only [hes, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      adjMatrix_apply, hG, top_adj, Matrix.vecMulVec, Matrix.of_apply]
    have hyy : (n : ℝ) * c * (y u * y v) = c := by
      dsimp [y]; rw [one_div_mul_one_div, ← sq, hsq]; field_simp [hn_pos.ne']
    rw [hyy]; by_cases huv : u = v <;> simp [huv, c]
  exact ⟨hc_pos, hy_pos, hy_unit, hMy, hν₁, hmat⟩

/-! ### Complete Graphs (Theorem 3.10) -/

/-- A connected finite graph of order at least `3` has exactly two distinct Euler-Sombor
eigenvalues if and only if it is complete. -/
theorem card_distinctEsEigenvalues_eq_two_iff_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (distinctEsEigenvalues G).card = 2 ↔ G = ⊤ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hcard
    obtain ⟨_, x, hx_pos, hx_unit, hGx, _, _⟩ := perronFrobenius_esMatrix hG
    obtain ⟨ν₂, hlt, hmat⟩ := (lemma_3_9_card_eq_two_iff hG hx_pos hx_unit hGx).mp hcard
    ext u v; simp only [top_adj]
    refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
    have hij := congrFun (congrFun hmat u) v
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne huv,
      mul_zero, sub_zero, Matrix.vecMulVec, Matrix.of_apply] at hij
    exact esMatrix_pos_iff_adj.mp (hij ▸ mul_pos (sub_pos.mpr hlt) (mul_pos (hx_pos u) (hx_pos v)))
  · intro htop
    obtain ⟨hc_pos, hy_pos, hy_unit, hMy, hν₁, hmat⟩ := esMatrix_eq_top_props htop hn
    let n : ℕ := Fintype.card V
    let c : ℝ := ((n - 1 : ℕ) : ℝ) * Real.sqrt 3
    let ν₁ : ℝ := ((n - 1 : ℕ) : ℝ) * c
    refine (lemma_3_9_card_eq_two_iff hG hy_pos hy_unit (hν₁.symm ▸ hMy)).mpr
      ⟨-c, ?_, hν₁.symm ▸ hmat⟩
    rw [hν₁]
    have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    nlinarith

/-! ### Bipartite Spectral Symmetry and Complete Bipartite Graphs (Lemma 3.11, Theorem 3.12) -/

/-- For a bipartite graph `G`, there is a `±1`-diagonal matrix `D` such that
`D * esMatrix G * D = -esMatrix G`. -/
theorem esMatrix_conj_diagonal_eq_neg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ∃ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) ∧
      Matrix.diagonal s * esMatrix G * Matrix.diagonal s = -esMatrix G := by
  obtain ⟨c⟩ := hG
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  refine ⟨s, fun v ↦ by dsimp [s]; split_ifs <;> simp, ?_⟩
  ext u v; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  by_cases huv : G.Adj u v
  · have hne : c u ≠ c v := c.valid huv
    have hmul : s u * s v = -1 := by
      dsimp [s]
      rcases (by omega : c u = 0 ∨ c u = 1) with hu | hu <;>
        rcases (by omega : c v = 0 ∨ c v = 1) with hv | hv <;> simp_all
    simp only [esMatrix_apply, huv, ↓reduceIte]
    rw [mul_assoc, mul_comm (eulerSomborWeight _ _), ← mul_assoc, hmul, neg_one_mul]
  · simp [esMatrix_apply, huv]

/-- For any finite bipartite graph, the ordered Euler-Sombor eigenvalues are symmetric about
zero: `esEigenvalues G (Fin.rev i) = -esEigenvalues G i`. -/
theorem IsBipartite.esEigenvalues_rev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (i : Fin (Fintype.card V)) :
    esEigenvalues G (Fin.rev i) = -esEigenvalues G i := by
  obtain ⟨s, hs, hconj⟩ := esMatrix_conj_diagonal_eq_neg hG
  have hH := isHermitian_esMatrix G
  have hneg := hH.eigenvalues₀_neg_conj_diagonal_sign hs (Fin.rev i)
  have hmat : -(Matrix.diagonal s * esMatrix G * Matrix.diagonal s) = esMatrix G := by
    rw [hconj, neg_neg]
  have hcongr : ∀ {M₁ M₂ : Matrix V V ℝ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      M₁ = M₂ → h₁.eigenvalues₀ = h₂.eigenvalues₀ := by rintro M₁ M₂ h₁ h₂ rfl; rfl
  have heq : (hH.conj_diagonal s).neg.eigenvalues₀ (Fin.rev i) = esEigenvalues G (Fin.rev i) := by
    rw [esEigenvalues_eq_eigenvalues₀]
    exact congrFun (hcongr (hH.conj_diagonal s).neg hH hmat) (Fin.rev i)
  rw [← heq, hneg, Fin.rev_rev, esEigenvalues_eq_eigenvalues₀]

private lemma rootMultiplicity_neg_of_eq_rev {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hH : A.IsHermitian)
    (hrev : ∀ i : Fin (Fintype.card V), hH.eigenvalues₀ (Fin.rev i) = -hH.eigenvalues₀ i)
    (μ : ℝ) :
    A.charpoly.rootMultiplicity (-μ) = A.charpoly.rootMultiplicity μ := by
  let e : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have heq : (Finset.univ : Finset (Fin (Fintype.card V))).val =
      Multiset.map Fin.rev (Finset.univ : Finset (Fin (Fintype.card V))).val := by
    have h := congrArg Finset.val (Finset.map_univ_equiv e).symm
    rwa [Finset.map_val] at h
  have hmap : Multiset.map hH.eigenvalues₀ Finset.univ.val =
      (Multiset.map hH.eigenvalues₀ Finset.univ.val).map Neg.neg := by
    conv_lhs => rw [heq, Multiset.map_map]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ hrev i
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, roots_charpoly_of_isHermitian hH]
  conv_lhs => rw [hmap]
  exact Multiset.count_map_eq_count' Neg.neg _ neg_injective μ

/-- For any finite bipartite graph, `-μ` and `μ` have equal algebraic multiplicity as eigenvalues
of `esMatrix G`. -/
theorem IsBipartite.rootMultiplicity_esMatrix_neg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (μ : ℝ) :
    (esMatrix G).charpoly.rootMultiplicity (-μ) = (esMatrix G).charpoly.rootMultiplicity μ :=
  rootMultiplicity_neg_of_eq_rev (isHermitian_esMatrix G) (fun i ↦ by
    simpa only [← esEigenvalues_eq_eigenvalues₀ G] using IsBipartite.esEigenvalues_rev hG i) μ

/-- For any finite bipartite graph, the ordered adjacency eigenvalues are symmetric about zero:
`G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i`. -/
theorem IsBipartite.adjEigenvalues_rev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (i : Fin (Fintype.card V)) :
    G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i :=
  SimpleGraph.IsBipartite.adjEigenvalues_rev hG i

/-- For any finite bipartite graph, `-μ` and `μ` have equal algebraic multiplicity as eigenvalues
of `G.adjMatrix ℝ`. -/
theorem IsBipartite.rootMultiplicity_adjMatrix_neg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (μ : ℝ) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity (-μ) =
      (G.adjMatrix ℝ).charpoly.rootMultiplicity μ :=
  rootMultiplicity_neg_of_eq_rev G.isHermitian_adjMatrix_real (fun i ↦ by
    simpa only [← G.adjEigenvalues_def] using IsBipartite.adjEigenvalues_rev hG i) μ

private lemma card_distinctEsEigenvalues_completeBipartiteGraph {a b : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj]
    (ha : 0 < a) (hb : 0 < b) (hab : 3 ≤ a + b) :
    (distinctEsEigenvalues (completeBipartiteGraph (Fin a) (Fin b))).card = 3 := by
  let K := completeBipartiteGraph (Fin a) (Fin b)
  have : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  have hKbip : K.IsBipartite := isCompleteBipartite_completeBipartiteGraph.isBipartite
  have hdegL : ∀ u : Fin a, K.degree (Sum.inl u) = b := fun u ↦ by
    rw [← K.card_neighborFinset_eq_degree, show K.neighborFinset (Sum.inl u) =
      Finset.univ.image Sum.inr from by ext v; rcases v with _ | _ <;> simp [K],
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hdegR : ∀ v : Fin b, K.degree (Sum.inr v) = a := fun v ↦ by
    rw [← K.card_neighborFinset_eq_degree, show K.neighborFinset (Sum.inr v) =
      Finset.univ.image Sum.inl from by ext u; rcases u with _ | _ <;> simp [K],
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  let wgt : ℝ := eulerSomborWeight (b : ℝ) (a : ℝ)
  have hwgt_pos : 0 < wgt :=
    eulerSomborWeight_pos (by exact_mod_cast hb) (by exact_mod_cast ha)
  have hes_apply : ∀ u v : Fin a ⊕ Fin b, esMatrix K u v = match u, v with
      | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => wgt
      | _, _ => 0 := fun u v ↦ by
    rcases u with u | u <;> rcases v with v | v <;>
      simp [K, hdegL, hdegR, wgt, eulerSomborWeight_comm]
  let x : Fin a ⊕ Fin b → ℝ :=
    Sum.elim (fun _ ↦ 1 / Real.sqrt (2 * (a : ℝ))) (fun _ ↦ 1 / Real.sqrt (2 * (b : ℝ)))
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hsqa : Real.sqrt (2 * (a : ℝ)) ^ 2 = 2 * (a : ℝ) := Real.sq_sqrt (by positivity)
  have hsqb : Real.sqrt (2 * (b : ℝ)) ^ 2 = 2 * (b : ℝ) := Real.sq_sqrt (by positivity)
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by rcases i with _ | _ <;> dsimp [x] <;> positivity
  let μ₁ : ℝ := wgt * Real.sqrt ((a : ℝ) * (b : ℝ))
  have hμ₁_pos : 0 < μ₁ := mul_pos hwgt_pos (Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos))
  have hsqrt_ab : Real.sqrt (2 * (a : ℝ)) * Real.sqrt (2 * (b : ℝ)) =
      2 * Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, hsqa, hsqb, Real.sq_sqrt (by positivity)]; ring
  have hKx : esMatrix K *ᵥ x = μ₁ • x := by
    ext u; rcases u with u | u
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hes_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, x, Sum.elim_inl, Sum.elim_inr, μ₁]
      rw [← mul_assoc, mul_comm (b : ℝ) wgt, mul_assoc, ratio_sqrt_mul ha_pos hb_pos]; ring
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hes_apply, zero_mul,
        Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, x, Sum.elim_inl, Sum.elim_inr, μ₁]
      rw [← mul_assoc, mul_comm (a : ℝ) wgt, mul_assoc, ratio_sqrt_mul hb_pos ha_pos,
        mul_comm (b : ℝ) a]; ring
  have hμ₁_sq : μ₁ ^ 2 = wgt ^ 2 * ((a : ℝ) * (b : ℝ)) := by
    dsimp [μ₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hprod : esMatrix K * (esMatrix K + μ₁ • (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ)) =
      (2 * μ₁ ^ 2) • Matrix.vecMulVec x x := by
    ext u v
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec, Matrix.of_apply,
      Matrix.mul_apply, Fintype.sum_sum_type]
    have hLHS : μ₁ * wgt = wgt ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ)) := by dsimp [μ₁]; ring
    rcases u with u | u <;> rcases v with v | v
    · simp only [hes_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, x, Sum.elim_inl]
      rw [hμ₁_sq, one_div_mul_one_div, ← sq (Real.sqrt _), hsqa]; field_simp [ha_pos.ne']
    · simp only [hes_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, x,
        Sum.elim_inl, Sum.elim_inr]
      rw [hLHS, hμ₁_sq, one_div_mul_one_div, hsqrt_ab]; field_simp
      rw [Real.sq_sqrt (by positivity)]
    · simp only [hes_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, x,
        Sum.elim_inl, Sum.elim_inr]
      rw [hLHS, hμ₁_sq, one_div_mul_one_div, mul_comm (Real.sqrt (2 * (b : ℝ))), hsqrt_ab]
      field_simp; rw [Real.sq_sqrt (by positivity)]
    · simp only [hes_apply, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, x, Sum.elim_inr]
      rw [hμ₁_sq, one_div_mul_one_div, ← sq (Real.sqrt _), hsqb]; field_simp [hb_pos.ne']
  let ν : Fin 3 → ℝ := ![μ₁, 0, -μ₁]
  have hprod' : (List.ofFn fun i : Fin (3 - 1) ↦
      esMatrix K - ν ⟨i.1 + 1, by omega⟩ •
        (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ)).prod =
      (∏ i : Fin (3 - 1), (μ₁ - ν ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
    have hL : (List.ofFn fun i : Fin (3 - 1) ↦
        esMatrix K - ν ⟨i.1 + 1, by omega⟩ •
          (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ)) =
        [esMatrix K - (0 : ℝ) • 1, esMatrix K - (-μ₁) • 1] := rfl
    have hR : (∏ i : Fin (3 - 1), (μ₁ - ν ⟨i.1 + 1, by omega⟩)) = 2 * μ₁ ^ 2 := by
      simp [Fin.prod_univ_two, ν]; ring
    rw [hL, hR]; simpa using hprod
  have hle := (lemma_3_9_card_le_of_prod_eq hKx (by omega : 2 ≤ 3) rfl hprod').1
  have hμ₁_eq : esEigenvalues K ⟨0, Fintype.card_pos⟩ = μ₁ := by
    rw [esEigenvalues_eq_eigenvalues₀]
    exact eigenvalues₀_zero_eq_of_pos_mulVec_eq_smul (isSymm_esMatrix K) (esMatrix_nonneg K)
      hx_pos hKx
  have hμ₁_mem : μ₁ ∈ distinctEsEigenvalues K :=
    (mem_distinctEsEigenvalues_iff K μ₁).mpr ⟨⟨0, Fintype.card_pos⟩, hμ₁_eq⟩
  have hneg_mem : -μ₁ ∈ distinctEsEigenvalues K := (mem_distinctEsEigenvalues_iff K (-μ₁)).mpr
    ⟨Fin.rev ⟨0, Fintype.card_pos⟩, by rw [IsBipartite.esEigenvalues_rev hKbip, hμ₁_eq]⟩
  have h0_mult : 1 ≤ (esMatrix K).charpoly.rootMultiplicity 0 := by
    rw [esMatrix_def]
    have htwins : ∀ {c : ℕ} (f : Fin c → Fin a ⊕ Fin b), Function.Injective f →
        (∀ i j w, K.Adj (f i) w ↔ K.Adj (f j) w) → 2 ≤ c →
        1 ≤ (K.weightedAdjMatrix eulerSomborWeight).charpoly.rootMultiplicity 0 := by
      intro c f hf hadj hc
      have hSc : 1 ≤ (Finset.univ.image f).card - 1 := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]; omega
      refine hSc.trans (K.le_rootMultiplicity_zero_charpoly_weightedAdjMatrix_of_falseTwins
        eulerSomborWeight fun u hu v hv ↦ ?_)
      obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv
      ext w; simpa [K.mem_neighborFinset] using hadj u' v' w
    rcases (by omega : 2 ≤ a ∨ 2 ≤ b) with ha2 | hb2
    · exact htwins Sum.inl Sum.inl_injective (fun _ _ w ↦ by rcases w with w | w <;> simp [K]) ha2
    · exact htwins Sum.inr Sum.inr_injective (fun _ _ w ↦ by rcases w with w | w <;> simp [K]) hb2
  have h0_mem : (0 : ℝ) ∈ distinctEsEigenvalues K := by
    rw [← distinctMatrixEigenvalues_esMatrix K, mem_distinctMatrixEigenvalues_iff]
    exact Polynomial.mem_roots'.mpr ⟨(esMatrix K).charpoly_monic.ne_zero,
      (Polynomial.rootMultiplicity_pos (esMatrix K).charpoly_monic.ne_zero).mp (by omega)⟩
  have hsub : ({μ₁, 0, -μ₁} : Finset ℝ) ⊆ distinctEsEigenvalues K := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hcard3 : ({μ₁, 0, -μ₁} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (by linarith [hμ₁_pos])]
    simp [hμ₁_pos.ne', (by linarith [hμ₁_pos] : μ₁ ≠ -μ₁)]
  exact le_antisymm hle (hcard3 ▸ Finset.card_le_card hsub)

/-- A connected bipartite graph of order at least `3` has three distinct Euler-Sombor
eigenvalues if and only if it is complete bipartite. -/
theorem card_distinctEsEigenvalues_eq_three_iff_isCompleteBipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hbip : G.IsBipartite) (hn : 3 ≤ Fintype.card V) :
    (distinctEsEigenvalues G).card = 3 ↔ G.IsCompleteBipartite := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hcard
    obtain ⟨hν₁_pos, x, hx_pos, hx_unit, hGx, _, _⟩ := perronFrobenius_esMatrix hG
    let ν₁ : ℝ := esEigenvalues G ⟨0, Fintype.card_pos⟩
    have hν₁_pos' : 0 < ν₁ := hν₁_pos
    have hν₁_mem : ν₁ ∈ distinctEsEigenvalues G :=
      (mem_distinctEsEigenvalues_iff G ν₁).mpr ⟨⟨0, Fintype.card_pos⟩, rfl⟩
    have hneg_mem : -ν₁ ∈ distinctEsEigenvalues G := (mem_distinctEsEigenvalues_iff G (-ν₁)).mpr
      ⟨Fin.rev ⟨0, Fintype.card_pos⟩, IsBipartite.esEigenvalues_rev hbip ⟨0, Fintype.card_pos⟩⟩
    have hpair_sub : ({ν₁, -ν₁} : Finset ℝ) ⊆ distinctEsEigenvalues G := fun μ hμ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl <;> assumption
    have hpair_card : ({ν₁, -ν₁} : Finset ℝ).card = 2 := Finset.card_pair (by linarith)
    have hssub : ({ν₁, -ν₁} : Finset ℝ) ⊂ distinctEsEigenvalues G :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨hpair_sub, fun heq ↦ by have := congrArg Finset.card heq; omega⟩
    obtain ⟨z, hz_mem, hz_not⟩ := Finset.exists_of_ssubset hssub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    have hz_neg_mem : -z ∈ distinctEsEigenvalues G := by
      obtain ⟨j, hj⟩ := (mem_distinctEsEigenvalues_iff G z).mp hz_mem
      exact (mem_distinctEsEigenvalues_iff G (-z)).mpr
        ⟨Fin.rev j, by rw [IsBipartite.esEigenvalues_rev hbip j, hj]⟩
    have hz0 : z = 0 := by
      by_contra hzne
      have h4_sub : ({ν₁, -ν₁, z, -z} : Finset ℝ) ⊆ distinctEsEigenvalues G := fun μ hμ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
        rcases hμ with rfl | rfl | rfl | rfl <;> assumption
      have hne1 : z ≠ -z := fun h ↦ hzne (by linarith)
      have hne2 : -z ≠ ν₁ := fun h ↦ hz_not.2 (by linarith)
      have hne3 : -z ≠ -ν₁ := fun h ↦ hz_not.1 (by linarith)
      have h4_card : ({ν₁, -ν₁, z, -z} : Finset ℝ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne1]
        · simp [Ne.symm hz_not.2, hne3.symm]
        · simp [(by linarith : ν₁ ≠ -ν₁), Ne.symm hz_not.1, hne2.symm]
      have hle := Finset.card_le_card h4_sub; omega
    have h0_mem : (0 : ℝ) ∈ distinctEsEigenvalues G := hz0 ▸ hz_mem
    let ν : Fin 3 → ℝ := ![ν₁, 0, -ν₁]
    have hanti : StrictAnti ν := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [ν] at hij ⊢ <;> linarith [hν₁_pos']
    have hrange : Finset.univ.image ν = distinctEsEigenvalues G := by
      have hsub3 : Finset.univ.image ν ⊆ distinctEsEigenvalues G := fun μ hμ ↦ by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, ν] at hμ
        obtain ⟨i, rfl⟩ := hμ; fin_cases i <;> assumption
      have hcard3 : (Finset.univ.image ν).card = 3 := by
        rw [Finset.card_image_of_injective _ hanti.injective, Finset.card_univ, Fintype.card_fin]
      exact Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hGx' : esMatrix G *ᵥ x = (isHermitian_esMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • x :=
      by simpa only [← esEigenvalues_eq_eigenvalues₀ G] using hGx
    have hfwd := lemma_3_8_forward_of_enum (isSymm_esMatrix G)
      (isIrreducible_esMatrix_of_connected hG) hx_pos hx_unit hGx' (by omega : 2 ≤ 3) hanti
      (hrange.trans (distinctMatrixEigenvalues_esMatrix G).symm)
    have hprod :
        esMatrix G * (esMatrix G + ν₁ • (1 : Matrix V V ℝ)) =
          (2 * ν₁ ^ 2) • Matrix.vecMulVec x x := by
      have hp : (List.ofFn fun i : Fin (3 - 1) ↦
          esMatrix G - ν ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)).prod =
          (∏ i : Fin (3 - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩)) • Matrix.vecMulVec x x := by
        simpa only [← esEigenvalues_eq_eigenvalues₀ G] using hfwd.2
      have hL : (List.ofFn fun i : Fin (3 - 1) ↦
          esMatrix G - ν ⟨i.1 + 1, by omega⟩ • (1 : Matrix V V ℝ)) =
          [esMatrix G - (0 : ℝ) • 1, esMatrix G - (-ν₁) • 1] := rfl
      have hR : (∏ i : Fin (3 - 1), (ν₁ - ν ⟨i.1 + 1, by omega⟩)) = 2 * ν₁ ^ 2 := by
        simp [Fin.prod_univ_two, ν]; ring
      rw [hL, List.prod_cons, List.prod_singleton, hR] at hp; simpa [ν] using hp
    obtain ⟨c⟩ := hbip
    let A : Set V := {v | c v = 0}
    let B : Set V := {v | c v = 1}
    obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
    obtain ⟨w₀⟩ := hG u₀ v₀
    have hw₀_pos : 0 < w₀.length :=
      Nat.pos_iff_ne_zero.mpr fun hlen ↦ huv₀ (Walk.eq_of_length_eq_zero hlen)
    cases w₀ with
    | nil => simp at hw₀_pos
    | @cons _ u₁ _ hadj _ =>
      have hcne : c u₀ ≠ c u₁ := c.valid hadj
      have hA_ne : A.Nonempty := by
        rcases (by omega : c u₀ = 0 ∨ c u₀ = 1) with hu | hu <;>
          [exact ⟨u₀, hu⟩; exact ⟨u₁, by simp only [A, Set.mem_ofPred_eq]; omega⟩]
      have hB_ne : B.Nonempty := by
        rcases (by omega : c u₀ = 0 ∨ c u₀ = 1) with hu | hu <;>
          [exact ⟨u₁, by simp only [B, Set.mem_ofPred_eq]; omega⟩; exact ⟨u₀, hu⟩]
      have hdisj : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
        simp only [A, B, Set.mem_ofPred_eq] at hvA hvB; omega
      have hunion : A ∪ B = Set.univ := Set.ext fun v ↦ by
        simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
      have hadj_opp : ∀ u v, (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) → G.Adj u v := fun u v huv ↦ by
        have hcu_ne_cv : c u ≠ c v := by
          rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
            simp only [A, B, Set.mem_ofPred_eq] at hu hv <;> omega
        have hsq0 : (esMatrix G * esMatrix G) u v = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
          by_cases hut : G.Adj u t
          · by_cases htv : G.Adj t v
            · exfalso; have := c.valid hut; have := c.valid htv; omega
            · simp [esMatrix_apply, htv]
          · simp [esMatrix_apply, hut]
        have hentry := congrFun (congrFun hprod u) v
        simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, hsq0, zero_add, Matrix.vecMulVec, Matrix.of_apply]
          at hentry
        have hpos_rhs : 0 < 2 * ν₁ ^ 2 * (x u * x v) :=
          mul_pos (mul_pos two_pos (sq_pos_of_pos hν₁_pos)) (mul_pos (hx_pos u) (hx_pos v))
        exact esMatrix_pos_iff_adj.mp (pos_of_mul_pos_right (hentry.symm ▸ hpos_rhs) hν₁_pos.le)
      refine ⟨A, B, hA_ne, hB_ne, hdisj, hunion, fun u v ↦ ⟨fun hadj_uv ↦ ?_, hadj_opp u v⟩⟩
      have hne_c : c u ≠ c v := c.valid hadj_uv
      rcases (by omega : c u = 0 ∨ c u = 1) with hu | hu <;>
        rcases (by omega : c v = 0 ∨ c v = 1) with hv | hv <;>
        [exact absurd (hu.trans hv.symm) hne_c; exact Or.inl ⟨hu, hv⟩;
         exact Or.inr ⟨hu, hv⟩; exact absurd (hu.trans hv.symm) hne_c]
  · intro hcb
    rw [isCompleteBipartite_iff_exists_iso_completeBipartiteGraph] at hcb
    obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := hcb
    have hcard_ab : Fintype.card V = a + b := by simpa using Fintype.card_congr e.toEquiv
    classical
    rw [distinctEsEigenvalues_congr G e]
    exact card_distinctEsEigenvalues_completeBipartiteGraph ha hb (by omega)

end Papers.arxiv_2502_08304

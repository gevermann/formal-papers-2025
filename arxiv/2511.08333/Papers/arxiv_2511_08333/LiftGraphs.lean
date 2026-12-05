module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.CoefficientLink
public import Papers.arxiv_2511_08333.Defs
public import Papers.arxiv_2511_08333.GraphWalks
public import Papers.arxiv_2511_08333.PathWalks
public import Papers.arxiv_2511_08333.PowerSums

/-!
# Lift Graphs of Types I and II

Formalization of Section 4 (`rem:K2K2`, `lem:cycle_unionLiftI`, `lem:inductiveLiftConst`, and
`shift_graph_using_path`) of `arXiv:2511.08333v1` under standard Lean axioms, together with
characteristic polynomial, walk-sum, trace, and isomorphism invariance APIs for `graphCopies`.

## Main declarations

- `Papers.«arxiv-2511.08333».charpoly_graphCopies`,
  `Papers.«arxiv-2511.08333».walkSum_graphCopies`,
  `Papers.«arxiv-2511.08333».trace_graphCopies_pow`,
  `Papers.«arxiv-2511.08333».polyTopCoeff_charpoly_adjMatrix_one`: matrix API for `graphCopies`
  and $\mathsf{c}_1(\mathrm{Char}_{A(\Gamma)}) = 0$.
- `Papers.«arxiv-2511.08333».isLiftGraphTypeI_of_iso`,
  `Papers.«arxiv-2511.08333».isLiftGraphTypeII_of_iso`: invariance of lift-graph properties
  under graph isomorphism.
- `Papers.«arxiv-2511.08333».isLiftGraphTypeI_two_copies_P2`: $2P_2$ is a $(4, 2)$-lift graph of
  type I (`\label{rem:K2K2}`).
- `Papers.«arxiv-2511.08333».isLiftGraphTypeI_cycle_union`: $C_f \cup C_{2^{f+1}(f+1)! - f}$ is
  an $(f + 2, f)$-lift graph of type I for $f \ge 3$ (`\label{lem:cycle_unionLiftI}`).
- `Papers.«arxiv-2511.08333».isLiftGraphTypeI_two_copies`,
  `Papers.«arxiv-2511.08333».exists_liftGraphTypeI`: doubling preserves and increases parameter $e$
  for type I lift graphs (`\label{lem:inductiveLiftConst}`), yielding $(e, f)$-lift graphs on
  `Fin n` for all $f \ge 2$ and $e \ge f + 2$.
- `Papers.«arxiv-2511.08333».isLiftGraphTypeII_path_union`,
  `Papers.«arxiv-2511.08333».exists_liftGraphTypeII`: $P_{e-1} \cup (2^m - 1) P_{e-1+2^m}$ is an
  $e$-lift graph of type II for $e \ge 3$ and $m = e + 1 + \nu_2(e!)$
  (`\label{shift_graph_using_path}`).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - `L543-547` (`\label{rem:K2K2}`): `isLiftGraphTypeI_two_copies_P2`.
  - `L592-620` (`\label{lem:cycle_unionLiftI}`): `isLiftGraphTypeI_cycle_union`.
  - `L624-627` (`\label{lem:inductiveLiftConst}`): `isLiftGraphTypeI_two_copies`,
    `exists_liftGraphTypeI`.
  - `L753-861` (`\label{shift_graph_using_path}`): `isLiftGraphTypeII_path_union`,
    `exists_liftGraphTypeII`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### `graphCopies` matrix API, trace/sum helpers, and isomorphism invariance -/

private lemma adjMatrix_graphCopies_apply {V : Type*} (d : ℕ) (G : SimpleGraph V)
    (p q : Σ _ : Fin d, V) :
    (graphCopies d G).toDigraph.adjMatrix ℤ p q =
      if p.1 = q.1 then G.toDigraph.adjMatrix ℤ p.2 q.2 else 0 := by
  classical
  rw [toDigraph_adjMatrix_int, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply,
    SimpleGraph.adjMatrix_apply, graphCopies_def]
  rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma adjMatrix_graphCopies_pow {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (G : SimpleGraph V) (k : ℕ) (p q : Σ _ : Fin d, V) :
    ((graphCopies d G).toDigraph.adjMatrix ℤ ^ k) p q =
      if p.1 = q.1 then (G.toDigraph.adjMatrix ℤ ^ k) p.2 q.2 else 0 := by
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩
    by_cases h1 : i = j
    · subst h1; by_cases h2 : u = v <;> simp [h2]
    · simp [h1, show (⟨i, u⟩ : Σ _ : Fin d, V) ≠ ⟨j, v⟩ from fun h ↦ h1 (congrArg Sigma.fst h)]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ r : Σ _ : Fin d, V,
        ((graphCopies d G).toDigraph.adjMatrix ℤ ^ k) p r *
          (graphCopies d G).toDigraph.adjMatrix ℤ r q =
          if p.1 = r.1 ∧ r.1 = q.1 then
            (G.toDigraph.adjMatrix ℤ ^ k) p.2 r.2 * G.toDigraph.adjMatrix ℤ r.2 q.2
          else 0 := fun r ↦ by
      rw [ih p r, adjMatrix_graphCopies_apply]; split_ifs <;> simp_all
    simp_rw [hterm]
    by_cases hpq : p.1 = q.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h), pow_succ, Matrix.mul_apply,
        Fintype.sum_sigma, sum_eq_single p.1]
      · exact sum_congr rfl fun v _ ↦ by simp [hpq]
      · intro i _ hine; exact sum_eq_zero fun v _ ↦ by simp [hine.symm]
      · intro hnot; exact absurd (mem_univ p.1) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
      exact sum_eq_zero fun r _ ↦ by
        split_ifs with hr
        · exact absurd (hr.1.trans hr.2) hpq
        · rfl

/-- Characteristic polynomial of `d` disjoint copies `graphCopies d G` equals `charpoly ^ d`. -/
theorem charpoly_graphCopies {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (G : SimpleGraph V) :
    ((graphCopies d G).toDigraph.adjMatrix ℤ).charpoly =
      (G.toDigraph.adjMatrix ℤ).charpoly ^ d := by
  induction d with
  | zero => rw [pow_zero]; exact Matrix.det_isEmpty
  | succ d ih =>
    let e : (Σ _ : Fin d, V) ⊕ V ≃ (Σ _ : Fin (d + 1), V) :=
      { toFun := fun
          | .inl ⟨i, u⟩ => ⟨i.castSucc, u⟩
          | .inr u => ⟨Fin.last d, u⟩
        invFun := fun ⟨i, u⟩ ↦ if h : i.1 < d then .inl ⟨⟨i.1, h⟩, u⟩ else .inr u
        left_inv := by rintro (⟨i, u⟩ | u) <;> simp
        right_inv := by
          rintro ⟨i, u⟩
          by_cases h : i.1 < d
          · simp [h]
          · have hi : i = Fin.last d := Fin.ext (by simp; omega); subst hi; simp }
    have hmat :
        Matrix.reindex e e ((graphCopies d G ⊕g G).toDigraph.adjMatrix ℤ) =
          (graphCopies (d + 1) G).toDigraph.adjMatrix ℤ := by
      classical
      ext ⟨i, u⟩ ⟨j, v⟩
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_sum_toDigraph]
      dsimp [e]
      by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
      · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₁]
        rw [adjMatrix_graphCopies_apply, adjMatrix_graphCopies_apply]; simp [Fin.ext_iff]
      · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [adjMatrix_graphCopies_apply, eq_comm, ite_eq_right_iff]; exact fun h ↦ absurd h hne
      · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
        simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [adjMatrix_graphCopies_apply, eq_comm, ite_eq_right_iff]; exact fun h ↦ absurd h hne
      · have hij : i = j := Fin.ext (by omega)
        simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂]
        rw [adjMatrix_graphCopies_apply, eq_comm, ite_eq_left_iff]; exact fun h ↦ absurd hij h
    rw [← hmat, Matrix.charpoly_reindex, charpoly_adjMatrix_sum, ih, pow_succ]

/-- Walk sum of `graphCopies d G` equals `d * walkSum (G.toDigraph.adjMatrix ℤ) k`. -/
theorem walkSum_graphCopies {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (G : SimpleGraph V) (k : ℕ) :
    walkSum ((graphCopies d G).toDigraph.adjMatrix ℤ) k =
      (d : ℤ) * walkSum (G.toDigraph.adjMatrix ℤ) k := by
  rw [walkSum_eq_sum, walkSum_eq_sum]
  simp_rw [adjMatrix_graphCopies_pow, Fintype.sum_sigma]
  have hinner : ∀ (i : Fin d) (u : V),
      (∑ j : Fin d, ∑ v : V, if i = j then (G.toDigraph.adjMatrix ℤ ^ k) u v else 0) =
        ∑ v : V, (G.toDigraph.adjMatrix ℤ ^ k) u v := fun i u ↦ by
    rw [sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact absurd (mem_univ i) hnot
  simp_rw [hinner, sum_const, card_fin, nsmul_eq_mul]

/-- Trace of `(graphCopies d G).toDigraph.adjMatrix ℤ ^ k` equals `d` times the trace for `G`. -/
theorem trace_graphCopies_pow {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (G : SimpleGraph V) (k : ℕ) :
    ((graphCopies d G).toDigraph.adjMatrix ℤ ^ k).trace =
      (d : ℤ) * ((G.toDigraph.adjMatrix ℤ ^ k).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, adjMatrix_graphCopies_pow, ↓reduceIte,
    Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul]

/-- For any finite simple graph `G`, `c_1(Char_{A(G)}) = 0` since `G` is loopless. -/
theorem polyTopCoeff_charpoly_adjMatrix_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly 1 = 0 := by
  let A := G.toDigraph.adjMatrix ℤ
  have hnew := intPolyPowerSum_monic_newton (Matrix.charpoly_monic A) (le_refl 1)
  have htr : intPolyPowerSum A.charpoly 1 = 0 := by
    rw [intPolyPowerSum_charpoly_eq_trace_pow, pow_one]
    change ∑ v : V, A v v = 0
    refine sum_eq_zero fun v _ ↦ ?_
    classical dsimp [A]; rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply]; simp
  rw [htr, show Icc 1 (1 - 1) = ∅ by simp, sum_empty, zero_add, Nat.cast_one, one_mul] at hnew
  linarith

/-- Trace of `(G₁ ⊕g G₂).toDigraph.adjMatrix ℤ ^ k` is the sum of the component traces. -/
theorem trace_adjMatrix_sum_pow {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (k : ℕ) :
    ((G₁ ⊕g G₂).toDigraph.adjMatrix ℤ ^ k).trace =
      (G₁.toDigraph.adjMatrix ℤ ^ k).trace + (G₂.toDigraph.adjMatrix ℤ ^ k).trace := by
  rw [← intPolyPowerSum_charpoly_eq_trace_pow, ← intPolyPowerSum_charpoly_eq_trace_pow,
    ← intPolyPowerSum_charpoly_eq_trace_pow, charpoly_adjMatrix_sum,
    intPolyPowerSum_monic_mul (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)]

private lemma reindex_adjMatrix_of_iso {U V : Type*} {G₁ : SimpleGraph U}
    {G₂ : SimpleGraph V} (φ : G₁ ≃g G₂) :
    Matrix.reindex φ.toEquiv φ.toEquiv (G₁.toDigraph.adjMatrix ℤ) =
      G₂.toDigraph.adjMatrix ℤ := by
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, toDigraph_adjMatrix_int,
    toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  have hadj : G₁.Adj (φ.symm u) (φ.symm v) ↔ G₂.Adj u v := φ.symm.map_adj_iff
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hadj.mp h1) h2
  · exact absurd (hadj.mpr h2) h1
  · rfl

/-- Graph isomorphisms preserve `IsLiftGraphTypeI`. -/
theorem isLiftGraphTypeI_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} (φ : G₁ ≃g G₂)
    {e f : ℕ} (hG₁ : IsLiftGraphTypeI G₁ e f) :
    IsLiftGraphTypeI G₂ e f := by
  rw [isLiftGraphTypeI_def] at hG₁ ⊢
  have hchar : (G₂.toDigraph.adjMatrix ℤ).charpoly = (G₁.toDigraph.adjMatrix ℤ).charpoly := by
    rw [← reindex_adjMatrix_of_iso φ, Matrix.charpoly_reindex]
  have hwalk : ∀ k, walkSum (G₂.toDigraph.adjMatrix ℤ) k =
      walkSum (G₁.toDigraph.adjMatrix ℤ) k := fun k ↦ by
    rw [← reindex_adjMatrix_of_iso φ, walkSum_reindex]
  rcases hG₁ with ⟨he2, hf1, hfe, h1a, h1b⟩
  exact ⟨he2, hf1, hfe, fun k ↦ by rw [hwalk k]; exact h1a k,
    fun k hk ↦ by rw [hchar]; exact h1b k hk⟩

/-- Graph isomorphisms preserve `IsLiftGraphTypeII`. -/
theorem isLiftGraphTypeII_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} (φ : G₁ ≃g G₂)
    {e : ℕ} (hG₁ : IsLiftGraphTypeII G₁ e) :
    IsLiftGraphTypeII G₂ e := by
  rw [isLiftGraphTypeII_def] at hG₁ ⊢
  have hchar : (G₂.toDigraph.adjMatrix ℤ).charpoly = (G₁.toDigraph.adjMatrix ℤ).charpoly := by
    rw [← reindex_adjMatrix_of_iso φ, Matrix.charpoly_reindex]
  have hwalk : ∀ k, walkSum (G₂.toDigraph.adjMatrix ℤ) k =
      walkSum (G₁.toDigraph.adjMatrix ℤ) k := fun k ↦ by
    rw [← reindex_adjMatrix_of_iso φ, walkSum_reindex]
  rcases hG₁ with ⟨h2a, h2b⟩
  exact ⟨fun k hk ↦ by rw [hwalk k]; exact h2a k hk, fun k hk ↦ by rw [hchar]; exact h2b k hk⟩

/-- Graph isomorphisms preserve and reflect `IsLiftGraphTypeI`. -/
theorem isLiftGraphTypeI_iff_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} (φ : G₁ ≃g G₂)
    (e f : ℕ) :
    IsLiftGraphTypeI G₁ e f ↔ IsLiftGraphTypeI G₂ e f :=
  ⟨isLiftGraphTypeI_of_iso φ, isLiftGraphTypeI_of_iso φ.symm⟩

/-- Graph isomorphisms preserve and reflect `IsLiftGraphTypeII`. -/
theorem isLiftGraphTypeII_iff_of_iso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {G₁ : SimpleGraph U} {G₂ : SimpleGraph V} (φ : G₁ ≃g G₂)
    (e : ℕ) :
    IsLiftGraphTypeII G₁ e ↔ IsLiftGraphTypeII G₂ e :=
  ⟨isLiftGraphTypeII_of_iso φ, isLiftGraphTypeII_of_iso φ.symm⟩

/-! ### Remark (`rem:K2K2`): $2P_2$ is a $(4, 2)$-lift graph of type I -/

private lemma mulVec_onesVec_pathGraph_two :
    (SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ *ᵥ onesVec (Fin 2) = onesVec (Fin 2) := by
  classical
  ext v; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, toDigraph_adjMatrix_int]
  fin_cases v <;> simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]

private lemma walkSum_pathGraph_two (k : ℕ) :
    walkSum ((SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ) k = 2 := by
  have hpow :
      ((SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin 2) =
        onesVec (Fin 2) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_onesVec_pathGraph_two, ih]
  rw [walkSum_def, hpow, dotProduct, Fin.sum_univ_two]; simp

private lemma charpoly_pathGraph_two :
    ((SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ).charpoly = X ^ 2 - 1 := by
  classical
  let A := (SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ
  have hA00 : A 0 0 = 0 := by simp [A, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply]
  have hA11 : A 1 1 = 0 := by simp [A, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply]
  have hA01 : A 0 1 = 1 := by
    simp [A, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  have hA10 : A 1 0 = 1 := by
    simp [A, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  have htr : A.trace = 0 := by rw [Matrix.trace, Fin.sum_univ_two]; simp [hA00, hA11]
  have hdet : A.det = -1 := by rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]; norm_num
  rw [show (SimpleGraph.pathGraph 2).toDigraph.adjMatrix ℤ = A from rfl,
    Matrix.charpoly_fin_two, htr, hdet]
  simp [sub_eq_add_neg]

/-- `graphCopies 2 (SimpleGraph.pathGraph 2)` is a $(4, 2)$-lift graph of type I
(`\label{rem:K2K2}`). -/
theorem isLiftGraphTypeI_two_copies_P2 :
    IsLiftGraphTypeI (graphCopies 2 (SimpleGraph.pathGraph 2)) 4 2 := by
  rw [isLiftGraphTypeI_def]
  refine ⟨by decide, by decide, by decide, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [walkSum_graphCopies, walkSum_pathGraph_two]; norm_num
  · rw [charpoly_graphCopies, charpoly_pathGraph_two]
    have hp : (X ^ 2 - 1 : ℤ[X]) ^ 2 = X ^ 4 - C 2 * X ^ 2 + 1 := by rw [map_ofNat]; ring
    have hdeg : (X ^ 4 - C 2 * X ^ 2 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
    rw [hp]; rcases mem_Icc.mp hk with ⟨hk1, hk3⟩
    interval_cases k <;>
      · rw [polyTopCoeff_of_le (by rw [hdeg]; decide), hdeg, coeff_add, coeff_sub,
          coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_one]
        decide

/-! ### Lemma (`lem:cycle_unionLiftI`): $(f + 2, f)$-lift graphs of type I from cycle unions -/

private lemma walkSum_cycleGraph {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    walkSum ((SimpleGraph.cycleGraph m).toDigraph.adjMatrix ℤ) k = (m : ℤ) * (2 : ℤ) ^ k := by
  classical
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : (SimpleGraph.cycleGraph (m₀ + 3)).toDigraph.adjMatrix ℤ *ᵥ onesVec (Fin (m₀ + 3)) =
      (2 : ℤ) • onesVec (Fin (m₀ + 3)) := by
    ext v; rw [toDigraph_adjMatrix_int, onesVec_def]
    change ((SimpleGraph.cycleGraph (m₀ + 3)).adjMatrix ℤ *ᵥ Function.const _ (1 : ℤ)) v = _
    rw [SimpleGraph.adjMatrix_mulVec_const_apply]
    have hdeg : (SimpleGraph.cycleGraph (m₀ + 3)).degree v = 2 := by
      convert SimpleGraph.cycleGraph_degree_three_le (n := m₀) (v := v)
    rw [hdeg]; simp
  have hpow :
      ((SimpleGraph.cycleGraph (m₀ + 3)).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin (m₀ + 3)) =
        ((2 : ℤ) ^ k) • onesVec (Fin (m₀ + 3)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul,
        pow_succ', mul_comm ((2 : ℤ) ^ k) 2]
  rw [walkSum_def, hpow, dotProduct_smul, smul_eq_mul]
  have hdot : onesVec (Fin (m₀ + 3)) ⬝ᵥ onesVec (Fin (m₀ + 3)) = (m₀ + 3 : ℤ) := by
    simp [dotProduct]
  rw [hdot, mul_comm]; norm_cast

private lemma two_pow_padicValNat_dvd_int (n : ℕ) : (2 : ℤ) ^ padicValNat 2 n ∣ (n : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact_mod_cast (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 n :
    2 ^ padicValNat 2 n ∣ n)

private lemma exists_odd_factor_two (n : ℕ) (hn : n ≠ 0) :
    ∃ q : ℕ, n = 2 ^ padicValNat 2 n * q ∧ ¬ 2 ∣ q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ordCompl[2] n, ?_, Nat.not_dvd_ordCompl Nat.prime_two hn⟩
  rw [Nat.padicValNat_def, ← Nat.factorization_def n Nat.prime_two]
  exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm

private lemma padicValNat_two_factorial_mono {a b : ℕ} (hab : a ≤ b) :
    padicValNat 2 a.factorial ≤ padicValNat 2 b.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero b)).mp
    (dvd_trans (pow_multiplicity_dvd 2 a.factorial) (Nat.factorial_dvd_factorial hab))

private lemma padicValNat_two_factorial_succ (k : ℕ) :
    padicValNat 2 (k + 1).factorial = padicValNat 2 k.factorial + padicValNat 2 (k + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.factorial_succ, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), Nat.succ_eq_add_one]
  omega

private lemma padicValNat_two_factorial_three : 1 ≤ padicValNat 2 (3 : ℕ).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le (Nat.factorial_ne_zero 3)]; decide

private lemma padicValNat_two_factorial_four : 3 ≤ padicValNat 2 (4 : ℕ).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le (Nat.factorial_ne_zero 4)]; decide

/-- For every integer $f \ge 3$, $C_f \cup C_{2^{f+1}(f+1)! - f}$ is an $(f + 2, f)$-lift graph
of type I (`\label{lem:cycle_unionLiftI}`). -/
theorem isLiftGraphTypeI_cycle_union {f : ℕ} (hf : 3 ≤ f) :
    IsLiftGraphTypeI
      (SimpleGraph.cycleGraph f ⊕g
        SimpleGraph.cycleGraph (2 ^ (f + 1) * (f + 1).factorial - f))
      (f + 2) f := by
  let n : ℕ := 2 ^ (f + 1) * (f + 1).factorial
  let m : ℕ := f + 1 + padicValNat 2 (f + 1).factorial
  have hfac_ge : f + 1 ≤ (f + 1).factorial := by
    rw [Nat.factorial_succ]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos f)
  have h2pow_ge : 4 ≤ 2 ^ (f + 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have hn_ge : 4 * (f + 1) ≤ n := Nat.mul_le_mul h2pow_ge hfac_ge
  have hnf_gt : f + 1 < n - f := by omega
  have hnf_ge3 : 3 ≤ n - f := by omega
  have hfn_le : f ≤ n := by omega
  let G := SimpleGraph.cycleGraph f ⊕g SimpleGraph.cycleGraph (n - f)
  let A := G.toDigraph.adjMatrix ℤ
  have hm_dvd_n : (2 : ℤ) ^ m ∣ (n : ℤ) := by
    rw [show m = (f + 1) + padicValNat 2 (f + 1).factorial from rfl, pow_add]
    push_cast [n]
    exact mul_dvd_mul_left ((2 : ℤ) ^ (f + 1)) (two_pow_padicValNat_dvd_int (f + 1).factorial)
  have htr : ∀ k ∈ Icc 1 (f + 1),
      (A ^ k).trace ≡ (if k = f then 2 * (f : ℤ) else 0) [ZMOD (n : ℤ)] := by
    intro k hk; have hk' := mem_Icc.mp hk
    have hk2 : k ∈ Icc 1 (n - f + 1) := mem_Icc.mpr ⟨hk'.1, by omega⟩
    rw [show A = G.toDigraph.adjMatrix ℤ from rfl, trace_adjMatrix_sum_pow,
      trace_cycleGraph_pow hf hk, trace_cycleGraph_pow hnf_ge3 hk2]
    have hkne2 : k ≠ n - f := by omega
    by_cases hkf : k = f <;> by_cases hodd : Odd k
    · obtain rfl := hkf; have hno : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      rw [ite_eq_left rfl, ite_eq_right (fun h ↦ h.1 rfl), ite_eq_right (fun h ↦ hno h.2),
        ite_eq_left ⟨rfl, hodd⟩, ite_eq_left ⟨hkne2, hodd⟩, add_zero]
    · obtain rfl := hkf; have hev : Even k := Nat.not_odd_iff_even.mp hodd
      rw [ite_eq_left rfl, ite_eq_right (fun h ↦ h.1 rfl), ite_eq_right (fun h ↦ h.1 rfl),
        ite_eq_right (fun h ↦ hodd h.2), ite_eq_right (fun h ↦ hodd h.2),
        ite_eq_left ⟨hkne2, hev⟩, show ((k : ℤ) * (k.choose (k / 2) : ℤ) + 2 * (k : ℤ)) +
          ((n - k : ℕ) : ℤ) * (k.choose (k / 2) : ℤ) =
          2 * (k : ℤ) + (n : ℤ) * (k.choose (k / 2) : ℤ) by zify [hfn_le]; ring]
      exact (Int.ModEq.refl _).add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    · rw [ite_eq_right hkf, ite_eq_left ⟨hkf, hodd⟩, ite_eq_left ⟨hkne2, hodd⟩, add_zero]
    · have hev : Even k := Nat.not_odd_iff_even.mp hodd
      rw [ite_eq_right hkf, ite_eq_right (fun h ↦ hodd h.2), ite_eq_left ⟨hkf, hev⟩,
        ite_eq_right (fun h ↦ hodd h.2), ite_eq_left ⟨hkne2, hev⟩, show (f : ℤ) *
          (k.choose (k / 2) : ℤ) + ((n - f : ℕ) : ℤ) * (k.choose (k / 2) : ℤ) =
          (n : ℤ) * (k.choose (k / 2) : ℤ) by zify [hfn_le]; ring]
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hpow_dvd : ∀ k ∈ Icc 1 (f - 1) ∪ ({f + 1} : Finset ℕ),
      (2 : ℤ) ^ m ∣ intPolyPowerSum A.charpoly k := by
    intro k hk; rw [intPolyPowerSum_charpoly_eq_trace_pow]
    have hk_icc : k ∈ Icc 1 (f + 1) := by
      simp only [mem_union, mem_Icc, mem_singleton] at hk; exact mem_Icc.mpr (by omega)
    have hkne : k ≠ f := by simp only [mem_union, mem_Icc, mem_singleton] at hk; omega
    have hmod := htr k hk_icc
    rw [ite_eq_right hkne, Int.modEq_zero_iff_dvd] at hmod
    exact dvd_trans hm_dvd_n hmod
  have hlink := monic_polyTopCoeff_congr_of_intPolyPowerSum_dvd (Matrix.charpoly_monic A)
    (by omega : 2 ≤ f) (by omega : f < m) hpow_dvd
  rw [isLiftGraphTypeI_def]
  refine ⟨by omega, by omega, by omega, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · change (2 : ℤ) ^ (f + 2 - 2) ∣ walkSum A k
    rw [show f + 2 - 2 = f by omega]
    have hws : walkSum A k = (n : ℤ) * (2 : ℤ) ^ k := by
      rw [show A = G.toDigraph.adjMatrix ℤ from rfl, walkSum_adjMatrix_sum,
        walkSum_cycleGraph hf k, walkSum_cycleGraph hnf_ge3 k]; zify [hfn_le]; ring
    rw [hws]
    have hdvd_f : (2 : ℤ) ^ f ∣ (n : ℤ) := by
      push_cast [n]; exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : f ≤ f + 1)) _
    exact dvd_mul_of_dvd_left hdvd_f _
  · rw [mem_Icc] at hk
    by_cases hkf : k = f
    · obtain rfl := hkf
      rw [ite_eq_left rfl, show k + 2 - k - 1 = 1 by omega, show k + 2 - k = 2 by omega, pow_one]
      have htr_k : intPolyPowerSum A.charpoly k ≡ 2 * (k : ℤ) [ZMOD (2 : ℤ) ^ m] := by
        rw [intPolyPowerSum_charpoly_eq_trace_pow]
        simpa using (htr k (mem_Icc.mpr ⟨by omega, by omega⟩)).of_dvd hm_dvd_n
      have hfac_split : padicValNat 2 (k + 1).factorial =
          padicValNat 2 (k - 1).factorial + padicValNat 2 k + padicValNat 2 (k + 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        rw [padicValNat_two_factorial_succ k]
        conv_lhs => rw [hk1, padicValNat_two_factorial_succ (k - 1), ← hk1]
      have hm_sub : m - padicValNat 2 (k - 1).factorial =
          k + 1 + padicValNat 2 k + padicValNat 2 (k + 1) := by dsimp [m]; omega
      have hcongr_prod : (2 : ℤ) ^ (m - padicValNat 2 (k - 1).factorial) ∣
          (k : ℤ) * (polyTopCoeff A.charpoly k + 2) := by
        have h3 := Int.modEq_iff_dvd.mp
          (hlink.1.symm.trans (htr_k.of_dvd (pow_dvd_pow (2 : ℤ) (by omega))))
        rwa [show 2 * (k : ℤ) - -(k : ℤ) * polyTopCoeff A.charpoly k =
          (k : ℤ) * (polyTopCoeff A.charpoly k + 2) by ring] at h3
      rcases exists_odd_factor_two k (by omega) with ⟨q, hk_eq, hk_ndvd⟩
      have hcongr3 : (2 : ℤ) ^ padicValNat 2 k * (2 : ℤ) ^ (k + 1) ∣
          (2 : ℤ) ^ padicValNat 2 k * ((q : ℤ) * (polyTopCoeff A.charpoly k + 2)) := by
        rw [← pow_add, add_comm (padicValNat 2 k) (k + 1), ← mul_assoc]
        rw [← (by exact_mod_cast hk_eq : (k : ℤ) = (2 : ℤ) ^ padicValNat 2 k * (q : ℤ))]
        exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hcongr_prod
      have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) (q : ℤ) :=
        (Int.prime_two.coprime_iff_not_dvd.mpr (by exact_mod_cast hk_ndvd)).pow_left
      rcases dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ k + 1))
        (hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left
          (pow_ne_zero _ (by norm_num))).mp hcongr3)) with ⟨t, ht⟩
      rw [Int.modEq_iff_dvd]; exact ⟨1 - t, by linarith⟩
    · rw [ite_eq_right hkf, Int.modEq_zero_iff_dvd]
      have hk_mem : k ∈ Icc 1 (f - 1) ∪ ({f + 1} : Finset ℕ) := by
        simp only [mem_union, mem_Icc, mem_singleton]; omega
      have hfac_le : padicValNat 2 k.factorial ≤ padicValNat 2 (f + 1).factorial :=
        padicValNat_two_factorial_mono hk.2
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by dsimp [m]; omega)) (hlink.2 k hk_mem)

/-! ### Lemma (`lem:inductiveLiftConst`): Inductive doubling and existence for type I -/

/-- If `G` is an $(e, f)$-lift graph of type I, then `graphCopies 2 G` is an $(e + 1, f)$-lift
graph of type I (`\label{lem:inductiveLiftConst}`). -/
theorem isLiftGraphTypeI_two_copies {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e f : ℕ} (hG : IsLiftGraphTypeI G e f) :
    IsLiftGraphTypeI (graphCopies 2 G) (e + 1) f := by
  rw [isLiftGraphTypeI_def] at hG ⊢
  rcases hG with ⟨he2, hf1, hfe, h1a, h1b⟩
  refine ⟨by omega, hf1, by omega, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [walkSum_graphCopies, show e + 1 - 2 = (e - 2) + 1 by omega, pow_succ']
    exact mul_dvd_mul_left 2 (h1a k)
  · rw [mem_Icc] at hk
    let p := (G.toDigraph.adjMatrix ℤ).charpoly
    have hp_mon : p.Monic := Matrix.charpoly_monic _
    have hcoeff : polyTopCoeff ((graphCopies 2 G).toDigraph.adjMatrix ℤ).charpoly k =
        ∑ j ∈ range (k + 1), polyTopCoeff p j * polyTopCoeff p (k - j) := by
      rw [charpoly_graphCopies, sq]
      exact polyTopCoeff_mul_of_natDegree_add (hp_mon.natDegree_mul hp_mon) k
    have hrange : range (k + 1) = insert 0 (insert k (Icc 1 (k - 1))) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    have hsum_split :
        ∑ j ∈ range (k + 1), polyTopCoeff p j * polyTopCoeff p (k - j) =
          2 * polyTopCoeff p k +
            ∑ j ∈ Icc 1 (k - 1), polyTopCoeff p j * polyTopCoeff p (k - j) := by
      rw [hrange]
      rcases eq_or_ne k 1 with rfl | hk1
      · have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
        rw [show Icc 1 (1 - 1) = ∅ by simp, insert_empty_eq, sum_insert h01, sum_singleton]
        simp [polyTopCoeff_monic_zero hp_mon]; ring
      · have hk2 : 2 ≤ k := by omega
        have h0_mem : (0 : ℕ) ∉ insert k (Icc 1 (k - 1)) := by
          simp only [mem_insert, mem_Icc, not_or]; omega
        have hk_mem : k ∉ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
        rw [sum_insert h0_mem, sum_insert hk_mem]
        simp [polyTopCoeff_monic_zero hp_mon]; ring
    have hmid : (2 : ℤ) ^ (e + 1 - k) ∣
        ∑ j ∈ Icc 1 (k - 1), polyTopCoeff p j * polyTopCoeff p (k - j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [mem_Icc] at hj
      by_cases hj1 : j = 1
      · subst hj1; rw [polyTopCoeff_charpoly_adjMatrix_one G, zero_mul]; exact dvd_zero _
      · by_cases hkj1 : k - j = 1
        · rw [hkj1, polyTopCoeff_charpoly_adjMatrix_one G, mul_zero]; exact dvd_zero _
        · have hdvd_i : ∀ i ∈ Icc 1 (e - 1), (2 : ℤ) ^ (e - i - 1) ∣ polyTopCoeff p i := by
            intro i hi; have hi' := mem_Icc.mp hi; have hmod := h1b i hi
            by_cases hif : i = f
            · subst hif; rw [ite_eq_left rfl] at hmod
              exact (hmod.of_dvd (pow_dvd_pow (2 : ℤ)
                (by omega : e - i - 1 ≤ e - i))).dvd_iff.mpr (dvd_refl _)
            · rw [ite_eq_right hif, Int.modEq_zero_iff_dvd] at hmod
              exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e - i - 1 ≤ e - i)) hmod
          have hmul := mul_dvd_mul (hdvd_i j (mem_Icc.mpr ⟨by omega, by omega⟩))
            (hdvd_i (k - j) (mem_Icc.mpr ⟨by omega, by omega⟩))
          rw [← pow_add] at hmul
          exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega :
            e + 1 - k ≤ (e - j - 1) + (e - (k - j) - 1))) hmul
    have hlead : 2 * polyTopCoeff p k ≡
        (if k = f then (2 : ℤ) ^ (e + 1 - f - 1) else 0) [ZMOD (2 : ℤ) ^ (e + 1 - k)] := by
      by_cases hke : k = e
      · subst hke; have hkf : k ≠ f := by omega
        rw [ite_eq_right hkf, show k + 1 - k = 1 by omega, pow_one]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _)
      · have hmod := h1b k (mem_Icc.mpr ⟨hk.1, by omega⟩)
        rw [Int.modEq_iff_dvd] at hmod ⊢
        rw [show (2 : ℤ) ^ (e + 1 - k) = 2 * (2 : ℤ) ^ (e - k) by rw [← pow_succ']; congr 1; omega]
        by_cases hkf : k = f
        · subst hkf; rw [ite_eq_left rfl] at hmod ⊢
          rw [show (2 : ℤ) ^ (e + 1 - k - 1) - 2 * polyTopCoeff p k =
              2 * ((2 : ℤ) ^ (e - k - 1) - polyTopCoeff p k) by
            rw [show e + 1 - k - 1 = (e - k - 1) + 1 by omega, pow_succ']; ring]
          exact mul_dvd_mul_left 2 hmod
        · rw [ite_eq_right hkf] at hmod ⊢; rw [zero_sub, dvd_neg] at hmod ⊢
          exact mul_dvd_mul_left 2 hmod
    rw [hcoeff, hsum_split]; simpa using hlead.add (Int.modEq_zero_iff_dvd.mpr hmid)

/-- Existence of an $(e, f)$-lift graph of type I on `Fin n` for all $f \ge 2$ and
$e \ge f + 2$. -/
theorem exists_liftGraphTypeI {e f : ℕ} (hf : 2 ≤ f) (hef : f + 2 ≤ e) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), IsLiftGraphTypeI G e f := by
  have hdiff : ∀ d : ℕ, ∃ V : Type, ∃ (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V), IsLiftGraphTypeI G (f + 2 + d) f := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      rcases eq_or_lt_of_le hf with rfl | hf3
      · exact ⟨_, inferInstance, inferInstance, graphCopies 2 (SimpleGraph.pathGraph 2),
          isLiftGraphTypeI_two_copies_P2⟩
      · exact ⟨_, inferInstance, inferInstance, _, isLiftGraphTypeI_cycle_union hf3⟩
    | succ d ih =>
      rcases ih with ⟨V, _, _, G, hG⟩
      exact ⟨_, inferInstance, inferInstance, graphCopies 2 G, isLiftGraphTypeI_two_copies hG⟩
  rcases hdiff (e - (f + 2)) with ⟨V, _, _, G, hG⟩
  rw [show f + 2 + (e - (f + 2)) = e by omega] at hG
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap φ.symm G
  let ψ : G ≃g G' := { toEquiv := φ, map_rel_iff' := fun {u v} ↦ by simp [G'] }
  exact ⟨Fintype.card V, G', isLiftGraphTypeI_of_iso ψ hG⟩

/-! ### Lemma (`shift_graph_using_path`): $e$-lift graphs of type II from path unions -/

private noncomputable abbrev pgMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  (SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ

private lemma pathGraph_adjMatrix_entry_pos {n : ℕ} {u v : Fin n}
    (h : (SimpleGraph.pathGraph n).Adj u v) : pgMat n u v = 1 := by
  classical rw [pgMat, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, ite_eq_left h]

private lemma pathGraph_adjMatrix_entry_neg {n : ℕ} {u v : Fin n}
    (h : ¬ (SimpleGraph.pathGraph n).Adj u v) : pgMat n u v = 0 := by
  classical rw [pgMat, toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, ite_eq_right h]

private lemma pathGraph_walk_mod_two {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) :
    ((v : ℤ) - (u : ℤ)) ≡ (p.length : ℤ) [ZMOD 2] := by
  induction p with
  | nil => simp [Int.ModEq.refl]
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.pathGraph_adj] at hadj
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep : ((b : ℤ) - (a : ℤ)) ≡ 1 [ZMOD 2] := by
      rcases hadj with hinc | hdec
      · rw [show (b : ℤ) - (a : ℤ) = 1 by omega]
      · rw [show (b : ℤ) - (a : ℤ) = -1 by omega]; decide
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using ih.add hstep

private lemma trace_pathGraph_pow_of_odd (n : ℕ) {k : ℕ} (hk : Odd k) :
    (pgMat n ^ k).trace = 0 := by
  classical
  rw [pgMat, trace_adjMatrix_pow_eq_sum_card_closed_walk]
  refine sum_eq_zero fun v _ ↦ ?_
  have hemp : IsEmpty { p : (SimpleGraph.pathGraph n).Walk v v // p.length = k } := by
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hmod := pathGraph_walk_mod_two p
    rw [sub_self, hp] at hmod
    have h2 : (2 : ℤ) ∣ (k : ℤ) := Int.modEq_zero_iff_dvd.mp hmod.symm
    rcases hk with ⟨m, rfl⟩; omega
  rw [@Fintype.card_eq_zero _ _ hemp]; rfl

private lemma trace_adjMatrix_sq_eq_walkSum_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.toDigraph.adjMatrix ℤ ^ 2).trace = walkSum (G.toDigraph.adjMatrix ℤ) 1 := by
  classical
  rw [Matrix.trace, walkSum_eq_sum, sq, pow_one]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [toDigraph_adjMatrix_int, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply,
    G.adj_comm v u]
  split_ifs <;> norm_num

private lemma walkSum_eq_sum_mulVec_onesVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : ℕ) :
    walkSum (G.toDigraph.adjMatrix ℤ) (a + b) =
      ∑ v : V,
        ((G.toDigraph.adjMatrix ℤ ^ a) *ᵥ onesVec V) v *
          ((G.toDigraph.adjMatrix ℤ ^ b) *ᵥ onesVec V) v := by
  classical
  let A := G.toDigraph.adjMatrix ℤ
  have hAsymm : Aᵀ = A := by simp [A, toDigraph_adjMatrix_int, SimpleGraph.transpose_adjMatrix]
  have hvec : onesVec V ᵥ* (A ^ a) = (A ^ a) *ᵥ onesVec V := by
    conv_lhs => rw [← show (A ^ a)ᵀ = A ^ a by rw [Matrix.transpose_pow, hAsymm],
      Matrix.vecMul_transpose]
  rw [walkSum_def, pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]; rfl

private def pathGraphRevIso (n : ℕ) :
    SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {u v} := by
    simp only [Fin.revPerm_apply, SimpleGraph.pathGraph_adj, Fin.val_rev]
    have hu := u.isLt; have hv := v.isLt; omega

private lemma pathGraph_adjMatrix_pow_reindex (n k : ℕ) :
    pgMat n ^ k =
      Matrix.reindex (pathGraphRevIso n).toEquiv (pathGraphRevIso n).toEquiv (pgMat n ^ k) := by
  have hmat := reindex_adjMatrix_of_iso (pathGraphRevIso n)
  have hre := ((Matrix.reindexAlgEquiv ℤ ℤ (pathGraphRevIso n).toEquiv).map_pow (pgMat n) k).symm
  change (Matrix.reindex (pathGraphRevIso n).toEquiv (pathGraphRevIso n).toEquiv
    (pgMat n)) ^ k = _ at hre
  rwa [hmat] at hre

private lemma pathGraph_open_mirror_val (n k : ℕ) (v v' : Fin n)
    (hvv : (v : ℕ) + (v' : ℕ) = n - 1) :
    (pgMat n ^ k *ᵥ onesVec (Fin n)) v = (pgMat n ^ k *ᵥ onesVec (Fin n)) v' := by
  let φ := pathGraphRevIso n
  have hv' : φ v = v' := Fin.ext (by simp [φ, pathGraphRevIso]; omega)
  have hpow := pathGraph_adjMatrix_pow_reindex n k
  have hφ : ∀ x, φ.toEquiv.symm (φ x) = x := fun x ↦ Equiv.symm_apply_apply φ.toEquiv x
  rw [← hv', Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  conv_rhs => rw [← φ.toEquiv.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  have hent := congrFun (congrFun hpow (φ v)) (φ u)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hφ, hφ] at hent
  change (pgMat n ^ k) v u * onesVec (Fin n) u =
    (pgMat n ^ k) (φ v) (φ u) * onesVec (Fin n) (φ u)
  rw [hent, onesVec_apply, onesVec_apply]

private lemma pathGraph_closed_mirror_val (n k : ℕ) (v v' : Fin n)
    (hvv : (v : ℕ) + (v' : ℕ) = n - 1) :
    (pgMat n ^ k) v v = (pgMat n ^ k) v' v' := by
  let φ := pathGraphRevIso n
  have hv' : φ v = v' := Fin.ext (by simp [φ, pathGraphRevIso]; omega)
  have hpow := pathGraph_adjMatrix_pow_reindex n k
  have hφ : ∀ x, φ.toEquiv.symm (φ x) = x := fun x ↦ Equiv.symm_apply_apply φ.toEquiv x
  have hent := congrFun (congrFun hpow (φ v)) (φ v)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hφ, hv'] at hent
  exact hent.symm

private lemma pathGraph_mulVec_cast {n n' k : ℕ} (h : n = n') (v : Fin n) (v' : Fin n')
    (hv : (v : ℕ) = (v' : ℕ)) :
    (pgMat n ^ k *ᵥ onesVec (Fin n)) v = (pgMat n' ^ k *ᵥ onesVec (Fin n')) v' := by
  subst h; congr 1; exact Fin.ext hv

private lemma sum_fin_eq_sum_range {N : ℕ} (g : Fin N → ℤ) :
    ∑ v : Fin N, g v = ∑ i ∈ range N, if h : i < N then g ⟨i, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range fun i : ℕ ↦ if h : i < N then g ⟨i, h⟩ else 0]
  exact sum_congr rfl fun v _ ↦ by simp [v.isLt]

private lemma sum_fin_split_mirror {n L M : ℕ} (hn : n = L + M + L) (g : Fin n → ℤ)
    (hsym : ∀ v v' : Fin n, (v : ℕ) + (v' : ℕ) = n - 1 → g v = g v') :
    ∑ v : Fin n, g v =
      2 * (∑ c : Fin L, g ⟨c.1, by omega⟩) + ∑ j : Fin M, g ⟨L + j.1, by omega⟩ := by
  let G : ℕ → ℤ := fun i ↦ if h : i < n then g ⟨i, h⟩ else 0
  rw [sum_fin_eq_sum_range]; change ∑ i ∈ range n, G i = _
  conv_lhs => rw [hn, sum_range_add, sum_range_add]
  have hrev : ∑ j ∈ range L, G (L + M + j) = ∑ c ∈ range L, G c := by
    rw [← Finset.sum_range_reflect (fun j ↦ G (L + M + j)) L]
    refine sum_congr rfl fun j hj ↦ ?_; rw [mem_range] at hj
    have h1 : L + M + (L - 1 - j) < n := by omega
    have h2 : j < n := by omega
    simp only [G, h1, h2, ↓reduceDIte]; exact hsym _ _ (by dsimp; omega)
  have hpre : ∑ c ∈ range L, G c = ∑ c : Fin L, g ⟨c.1, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range G]
    refine sum_congr rfl fun c _ ↦ by simp [G, show c.1 < n by omega]
  have hmid : ∑ j ∈ range M, G (L + j) = ∑ j : Fin M, g ⟨L + j.1, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ G (L + j))]
    refine sum_congr rfl fun j _ ↦ ?_
    have hlt : L + j.1 < n := by omega
    simp only [G, hlt, ↓reduceDIte]
  rw [hrev, hpre, hmid]; ring

private lemma sum_fin_split_mirror_two {n L K : ℕ} (hn : n = L + (1 + K + 1) + L)
    (g : Fin n → ℤ) (hsym : ∀ v v' : Fin n, (v : ℕ) + (v' : ℕ) = n - 1 → g v = g v') :
    ∑ v : Fin n, g v =
      2 * (∑ c : Fin L, g ⟨c.1, by omega⟩) + 2 * g ⟨L, by omega⟩ +
        ∑ j : Fin K, g ⟨L + 1 + j.1, by omega⟩ := by
  rw [sum_fin_split_mirror hn g hsym]
  let G : ℕ → ℤ := fun i ↦ if h : L + i < n then g ⟨L + i, h⟩ else 0
  have hM : ∑ j : Fin (1 + K + 1), g ⟨L + j.1, by omega⟩ =
      2 * g ⟨L, by omega⟩ + ∑ j : Fin K, g ⟨L + 1 + j.1, by omega⟩ := by
    have h1 : ∑ j : Fin (1 + K + 1), g ⟨L + j.1, by omega⟩ = ∑ i ∈ range (1 + K + 1), G i := by
      rw [← Fin.sum_univ_eq_sum_range G]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [G, show L + j.1 < n by omega, ↓reduceDIte]
    rw [h1, sum_range_add, sum_range_add, sum_range_one, sum_range_one, add_zero]
    have h0 : G 0 = g ⟨L, by omega⟩ := by
      have hlt : L + 0 < n := by omega
      simp only [G, hlt, ↓reduceDIte]; rfl
    have hK : G (1 + K) = g ⟨L, by omega⟩ := by
      have hlt : L + (1 + K) < n := by omega
      simp only [G, hlt, ↓reduceDIte]; exact hsym _ _ (by dsimp; omega)
    have hmid : ∑ j ∈ range K, G (1 + j) = ∑ j : Fin K, g ⟨L + 1 + j.1, by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ G (1 + j))]
      refine sum_congr rfl fun j _ ↦ ?_
      have hj := j.isLt; have hlt : L + (1 + j.1) < n := by omega
      simp only [G, hlt, ↓reduceDIte]; exact congrArg g (Fin.ext (add_assoc L 1 j.1).symm)
    rw [h0, hK, hmid]; ring
  rw [hM]; ring

private lemma isCCentral_fin_left {n : ℕ} (hn : 2 ≤ n) (c : ℕ) (hc : 2 * c ≤ n - 1) :
    IsCCentral c (⟨c, by omega⟩ : Fin n) :=
  (isCCentral_iff_min_eq hn c ⟨c, by omega⟩).mpr (by dsimp; omega)

private lemma isCCentral_fin_middle {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    IsCCentral (min (v : ℕ) (n - 1 - (v : ℕ))) v :=
  (isCCentral_iff_min_eq hn _ v).mpr rfl

private lemma sum_free_open_center {n L M a b : ℕ} (hn : 2 ≤ n) (hM : L + M ≤ n)
    (ha : a ≤ L) (hb : b ≤ L) (hR : ∀ j : Fin M, L ≤ n - 1 - (L + j.1)) :
    ∑ j : Fin M,
        (pgMat n ^ a *ᵥ onesVec (Fin n)) ⟨L + j.1, by omega⟩ *
          (pgMat n ^ b *ᵥ onesVec (Fin n)) ⟨L + j.1, by omega⟩ =
      (M : ℤ) * (2 : ℤ) ^ (a + b) := by
  have ht : ∀ j : Fin M,
      (pgMat n ^ a *ᵥ onesVec (Fin n)) ⟨L + j.1, by omega⟩ *
        (pgMat n ^ b *ᵥ onesVec (Fin n)) ⟨L + j.1, by omega⟩ = (2 : ℤ) ^ (a + b) := fun j ↦ by
    have hj := j.isLt; have hRj := hR j
    let w : Fin n := ⟨L + j.1, by omega⟩
    have hwc := isCCentral_fin_middle hn w
    have hcg : L ≤ min (w : ℕ) (n - 1 - (w : ℕ)) := by dsimp [w]; omega
    rw [free_walk_of_path_graph_open hn hwc (ha.trans hcg),
      free_walk_of_path_graph_open hn hwc (hb.trans hcg), ← pow_add]
  rw [Finset.sum_congr rfl fun j _ ↦ ht j, sum_const, card_fin, nsmul_eq_mul]

private lemma sum_free_closed_center {n L M k : ℕ} (hn : 2 ≤ n) (hM : L + M ≤ n)
    (hk : k ≤ 2 * L) (heven : ¬ Odd k) (hR : ∀ j : Fin M, 2 * L ≤ 2 * (n - 1 - (L + j.1))) :
    ∑ j : Fin M, (pgMat n ^ k) ⟨L + j.1, by omega⟩ ⟨L + j.1, by omega⟩ =
      (M : ℤ) * (k.choose (k / 2) : ℤ) := by
  have ht : ∀ j : Fin M,
      (pgMat n ^ k) ⟨L + j.1, by omega⟩ ⟨L + j.1, by omega⟩ = (k.choose (k / 2) : ℤ) := fun j ↦ by
    have hj := j.isLt; have hRj := hR j
    let w : Fin n := ⟨L + j.1, by omega⟩
    have hwc := isCCentral_fin_middle hn w
    have hcg : 2 * L ≤ 2 * min (w : ℕ) (n - 1 - (w : ℕ)) := by dsimp [w]; omega
    have hcl := free_walk_of_path_graph_closed hn hwc (hk.trans hcg)
    rwa [ite_eq_right heven] at hcl
  rw [Finset.sum_congr rfl fun j _ ↦ ht j, sum_const, card_fin, nsmul_eq_mul]

private lemma walkSum_pathUnion_mod (n₁ m k : ℕ) :
    walkSum ((SimpleGraph.pathGraph n₁ ⊕g
      graphCopies (2 ^ m - 1) (SimpleGraph.pathGraph (n₁ + 2 ^ m))).toDigraph.adjMatrix ℤ) k ≡
      walkSum (pgMat n₁) k - walkSum (pgMat (n₁ + 2 ^ m)) k [ZMOD (2 : ℤ) ^ m] := by
  have h12m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [walkSum_adjMatrix_sum, walkSum_graphCopies]
  have hsub : ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - 1 := by zify [h12m]
  rw [hsub, Int.modEq_iff_dvd]
  exact ⟨-walkSum (pgMat (n₁ + 2 ^ m)) k, by dsimp [pgMat]; ring⟩

private lemma trace_pathUnion_mod (n₁ m k : ℕ) :
    (((SimpleGraph.pathGraph n₁ ⊕g
      graphCopies (2 ^ m - 1)
        (SimpleGraph.pathGraph (n₁ + 2 ^ m))).toDigraph.adjMatrix ℤ ^ k).trace) ≡
      (pgMat n₁ ^ k).trace - (pgMat (n₁ + 2 ^ m) ^ k).trace [ZMOD (2 : ℤ) ^ m] := by
  have h12m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [trace_adjMatrix_sum_pow, trace_graphCopies_pow]
  have hsub : ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - 1 := by zify [h12m]
  rw [hsub, Int.modEq_iff_dvd]
  exact ⟨-(pgMat (n₁ + 2 ^ m) ^ k).trace, by dsimp [pgMat]; ring⟩

private lemma liftTypeII_coeff_of_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {e m : ℕ} (he4 : 4 ≤ e) (he_even : Even e)
    (hm : m = e + 1 + padicValNat 2 e.factorial)
    (htr : ∀ k ∈ Icc 1 (e + 1), (2 : ℤ) ^ m ∣ ((G.toDigraph.adjMatrix ℤ ^ k).trace)) :
    ∀ k ∈ Icc 1 (e + 1),
      (2 : ℤ) ^ (e + 2 - k) ∣ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k := by
  let A := G.toDigraph.adjMatrix ℤ
  have hfac_ge3 : 3 ≤ padicValNat 2 e.factorial :=
    padicValNat_two_factorial_four.trans (padicValNat_two_factorial_mono he4)
  have hpow_dvd : ∀ k ∈ Icc 1 (e + 2 - 1), (2 : ℤ) ^ m ∣ intPolyPowerSum A.charpoly k := by
    intro k hk; rw [intPolyPowerSum_charpoly_eq_trace_pow]; exact htr k (by simpa using hk)
  have hlink := (monic_polyTopCoeff_dvd_and_powerSum_congr (Matrix.charpoly_monic A)
    (by omega : 1 ≤ e + 2) (by omega : e + 2 < m) hpow_dvd).1
  have hodd_e1 : ¬ 2 ∣ e + 1 := by rcases he_even with ⟨t, rfl⟩; omega
  have h0 : padicValNat 2 (e + 1) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hodd_e1
  have hval_e1 : padicValNat 2 (e + 1).factorial = padicValNat 2 e.factorial := by
    rw [padicValNat_two_factorial_succ e, h0, add_zero]
  intro k hk; have hk' := mem_Icc.mp hk
  have hfac_le : padicValNat 2 k.factorial ≤ padicValNat 2 e.factorial := by
    rw [← hval_e1]; exact padicValNat_two_factorial_mono hk'.2
  exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : e + 2 - k ≤ m - padicValNat 2 k.factorial))
    (hlink k (mem_Icc.mpr ⟨hk'.1, by omega⟩))

private lemma liftTypeII_coeff_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {e m : ℕ} (he3 : 3 ≤ e) (he_odd : Odd e)
    (hm : m = e + 1 + padicValNat 2 e.factorial)
    (hwalk : (2 : ℤ) ^ 2 ∣ walkSum (G.toDigraph.adjMatrix ℤ) ((e + 1) / 2))
    (htr : ∀ k ∈ Icc 1 e, (2 : ℤ) ^ m ∣ ((G.toDigraph.adjMatrix ℤ ^ k).trace)) :
    ∀ k ∈ Icc 1 (e + 1),
      (2 : ℤ) ^ (e + 2 - k) ∣ polyTopCoeff (G.toDigraph.adjMatrix ℤ).charpoly k := by
  let A := G.toDigraph.adjMatrix ℤ
  have hfac_ge1 : 1 ≤ padicValNat 2 e.factorial :=
    padicValNat_two_factorial_three.trans (padicValNat_two_factorial_mono he3)
  have hpow_dvd : ∀ k ∈ Icc 1 (e + 1 - 1), (2 : ℤ) ^ m ∣ intPolyPowerSum A.charpoly k := by
    intro k hk; rw [intPolyPowerSum_charpoly_eq_trace_pow]; exact htr k (by simpa using hk)
  have hlink := monic_polyTopCoeff_dvd_and_powerSum_congr (Matrix.charpoly_monic A)
    (by omega : 1 ≤ e + 1) (by omega : e + 1 < m) hpow_dvd
  intro k hk; rw [mem_Icc] at hk
  rcases eq_or_lt_of_le hk.2 with rfl | hk_lt
  · rw [show e + 2 - (e + 1) = 1 by omega, pow_one]
    have hval_lt : padicValNat 2 (e + 1) + 1 ≤ e + 1 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hpow_le : 2 ^ padicValNat 2 (e + 1) ≤ e + 1 := by
        rw [Nat.padicValNat_def]; exact Nat.le_of_dvd (by omega) (pow_multiplicity_dvd 2 (e + 1))
      have hlt : padicValNat 2 (e + 1) < 2 ^ padicValNat 2 (e + 1) := Nat.lt_two_pow_self
      omega
    have hburn := burnside_trace_congruence G (by omega : 3 ≤ e + 1)
    have hev_e1 : ¬ Odd (e + 1) := by
      rcases he_odd with ⟨t, rfl⟩; exact Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩
    rw [ite_eq_right hev_e1] at hburn
    have hmod_burn : (2 : ℤ) ^ (padicValNat 2 (e + 1) + 1) ∣ (2 * ((e + 1 : ℕ) : ℤ)) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 (two_pow_padicValNat_dvd_int (e + 1))
    have hrhs_dvd : (2 : ℤ) ^ (padicValNat 2 (e + 1) + 1) ∣
        -(((e + 1) / 2 : ℕ) : ℤ) * walkSum A ((e + 1) / 2) := by
      have he1_eq : e + 1 = 2 * ((e + 1) / 2) := by rcases he_odd with ⟨t, rfl⟩; omega
      have hval_half : padicValNat 2 (e + 1) = padicValNat 2 ((e + 1) / 2) + 1 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.padicValNat_def, Nat.padicValNat_def]; conv_lhs => rw [he1_eq]
        rw [Nat.multiplicity_mul (by decide) (by omega), multiplicity_self (by decide), add_comm]
      rw [hval_half, add_assoc, pow_add, neg_mul]
      exact dvd_neg.mpr (mul_dvd_mul (two_pow_padicValNat_dvd_int ((e + 1) / 2)) hwalk)
    have hsum_mod := (hburn.of_dvd hmod_burn).trans (Int.modEq_zero_iff_dvd.mpr hrhs_dvd)
    have hsum_split : (∑ d ∈ (e + 1).divisors, (Nat.totient ((e + 1) / d) : ℤ) *
        (A ^ d).trace) = (A ^ (e + 1)).trace +
        ∑ d ∈ (e + 1).divisors.erase (e + 1), (Nat.totient ((e + 1) / d) : ℤ) *
          (A ^ d).trace := by
      have hmem : e + 1 ∈ (e + 1).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
      rw [← Finset.add_sum_erase _ _ hmem, Nat.div_self (by omega), Nat.totient_one,
        Nat.cast_one, one_mul]
    have hproper_dvd : (2 : ℤ) ^ (padicValNat 2 (e + 1) + 1) ∣
        ∑ d ∈ (e + 1).divisors.erase (e + 1),
          (Nat.totient ((e + 1) / d) : ℤ) * (A ^ d).trace := by
      refine Finset.dvd_sum fun d hd ↦ ?_; rw [mem_erase, Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; rw [zero_dvd_iff] at hd; omega
      have hd_le : d ≤ e := Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd.2.1)
        hd.1)
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega))
        (htr d (mem_Icc.mpr ⟨hd_pos, hd_le⟩))) _
    have htr_e1_dvd : (2 : ℤ) ^ (padicValNat 2 (e + 1) + 1) ∣ (A ^ (e + 1)).trace := by
      rw [hsum_split, Int.modEq_zero_iff_dvd] at hsum_mod; simpa using dvd_sub hsum_mod hproper_dvd
    have hnewt_mod : intPolyPowerSum A.charpoly (e + 1) ≡
        -((e + 1 : ℕ) : ℤ) * polyTopCoeff A.charpoly (e + 1) [ZMOD (2 : ℤ) ^ (e + 1)] := by
      have htmp := hlink.2
      rw [show e + 1 - 1 = e by omega, show m - padicValNat 2 e.factorial = e + 1 by omega] at htmp
      exact htmp
    have hnewt_dvd : (2 : ℤ) ^ (padicValNat 2 (e + 1) + 1) ∣
        ((e + 1 : ℕ) : ℤ) * polyTopCoeff A.charpoly (e + 1) := by
      have h1 := hnewt_mod.of_dvd (pow_dvd_pow (2 : ℤ) hval_lt)
      rw [intPolyPowerSum_charpoly_eq_trace_pow] at h1
      have h2 : -(((e + 1 : ℕ) : ℤ) * polyTopCoeff A.charpoly (e + 1)) ≡ 0
          [ZMOD (2 : ℤ) ^ (padicValNat 2 (e + 1) + 1)] := by
        rw [← neg_mul]; exact h1.symm.trans (Int.modEq_zero_iff_dvd.mpr htr_e1_dvd)
      exact dvd_neg.mp (Int.modEq_zero_iff_dvd.mp h2)
    rcases exists_odd_factor_two (e + 1) (by omega) with ⟨q, he1_eq, he1_ndvd⟩
    have hcongr3 : (2 : ℤ) ^ padicValNat 2 (e + 1) * 2 ∣
        (2 : ℤ) ^ padicValNat 2 (e + 1) * ((q : ℤ) * polyTopCoeff A.charpoly (e + 1)) := by
      rw [← pow_succ, ← mul_assoc]
      rwa [← (by exact_mod_cast he1_eq :
        ((e + 1 : ℕ) : ℤ) = (2 : ℤ) ^ padicValNat 2 (e + 1) * (q : ℤ))]
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) :=
      Int.prime_two.coprime_iff_not_dvd.mpr (by exact_mod_cast he1_ndvd)
    exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))).mp hcongr3)
  · have hke : k ≤ e := by omega
    have hfac_le : padicValNat 2 k.factorial ≤ padicValNat 2 e.factorial :=
      padicValNat_two_factorial_mono hke
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hlink.1 k (mem_Icc.mpr ⟨hk.1, hke⟩))

private lemma pathGraph_mulVec_onesVec_one {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (pgMat n *ᵥ onesVec (Fin n)) v = if (v : ℕ) = 0 ∨ (v : ℕ) = n - 1 then 1 else 2 := by
  by_cases hv0 : (v : ℕ) = 0
  · rw [ite_eq_left (Or.inl hv0), Matrix.mulVec, dotProduct, sum_eq_single ⟨1, by omega⟩]
    · rw [pathGraph_adjMatrix_entry_pos (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega))),
        onesVec_apply, mul_one]
    · intro u _ hune; have hval : (u : ℕ) ≠ 1 := fun h ↦ hune (Fin.ext h)
      rw [pathGraph_adjMatrix_entry_neg (by rw [SimpleGraph.pathGraph_adj]; omega), zero_mul]
    · intro hnot; exact absurd (mem_univ _) hnot
  · by_cases hvn : (v : ℕ) = n - 1
    · rw [ite_eq_left (Or.inr hvn)]; conv_lhs => rw [← pow_one (pgMat n)]
      rw [pathGraph_open_mirror_val n 1 v ⟨0, by omega⟩ (by dsimp; omega),
        pow_one, Matrix.mulVec, dotProduct, sum_eq_single ⟨1, by omega⟩]
      · rw [pathGraph_adjMatrix_entry_pos (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)),
          onesVec_apply, mul_one]
      · intro u _ hune; have hval : (u : ℕ) ≠ 1 := fun h ↦ hune (Fin.ext h)
        rw [pathGraph_adjMatrix_entry_neg (by rw [SimpleGraph.pathGraph_adj]; dsimp; omega),
          zero_mul]
      · intro hnot; exact absurd (mem_univ _) hnot
    · rw [ite_eq_right (by omega)]
      simpa using free_walk_of_path_graph_open (n := n) (c := min v.1 (n - 1 - v.1)) (k := 1)
        hn (isCCentral_fin_middle hn v) (by omega)

private lemma pathGraph_mulVec_onesVec_two_left {n : ℕ} (hn : 4 ≤ n) (v : Fin n)
    (hv : (v : ℕ) ≤ n - 3) :
    (pgMat n ^ 2 *ᵥ onesVec (Fin n)) v =
      if (v : ℕ) = 0 then 2 else if (v : ℕ) = 1 then 3 else 4 := by
  have hmul : (pgMat n ^ 2 *ᵥ onesVec (Fin n)) v =
      ∑ u : Fin n, pgMat n v u * (pgMat n *ᵥ onesVec (Fin n)) u := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  have hn2 : 2 ≤ n := by omega
  by_cases hv0 : (v : ℕ) = 0
  · rw [ite_eq_left hv0, hmul, sum_eq_single ⟨1, by omega⟩]
    · rw [pathGraph_adjMatrix_entry_pos (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega))),
        pathGraph_mulVec_onesVec_one hn2 ⟨1, by omega⟩, ite_eq_right (by dsimp; omega), one_mul]
    · intro u _ hune; have hval : (u : ℕ) ≠ 1 := fun h ↦ hune (Fin.ext h)
      rw [pathGraph_adjMatrix_entry_neg (by rw [SimpleGraph.pathGraph_adj]; omega), zero_mul]
    · intro hnot; exact absurd (mem_univ _) hnot
  · by_cases hv1 : (v : ℕ) = 1
    · rw [ite_eq_right hv0, ite_eq_left hv1, hmul]
      have hsub : ∑ u : Fin n, pgMat n v u * (pgMat n *ᵥ onesVec (Fin n)) u =
          ∑ u ∈ ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)),
            pgMat n v u * (pgMat n *ᵥ onesVec (Fin n)) u := by
        refine (Finset.sum_subset (subset_univ _) fun u _ hu ↦ ?_).symm
        simp only [mem_insert, mem_singleton, not_or] at hu
        have hne0 : (u : ℕ) ≠ 0 := fun h ↦ hu.1 (Fin.ext h)
        have hne2 : (u : ℕ) ≠ 2 := fun h ↦ hu.2 (Fin.ext h)
        rw [pathGraph_adjMatrix_entry_neg (by rw [SimpleGraph.pathGraph_adj]; omega), zero_mul]
      rw [hsub, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
        pathGraph_adjMatrix_entry_pos (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))),
        pathGraph_adjMatrix_entry_pos (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp; omega))),
        pathGraph_mulVec_onesVec_one hn2 ⟨0, by omega⟩,
        pathGraph_mulVec_onesVec_one hn2 ⟨2, by omega⟩,
        ite_eq_left (Or.inl rfl), ite_eq_right (by dsimp; omega)]
      norm_num
    · rw [ite_eq_right hv0, ite_eq_right hv1]
      simpa [pgMat] using free_walk_of_path_graph_open (n := n) (c := min v.1 (n - 1 - v.1))
        (k := 2) hn2 (isCCentral_fin_middle hn2 v) (by omega)

private lemma walkSum_pathGraph_thirty_four (k : ℕ) (hk : k ≤ 3) :
    walkSum (pgMat 34) k =
      if k = 0 then 34 else if k = 1 then 66 else if k = 2 then 130 else 256 := by
  have hn4 : 4 ≤ 34 := by decide
  have hn2 : 2 ≤ 34 := by decide
  have h0 : ∀ v : Fin 34, (pgMat 34 ^ 0 *ᵥ onesVec (Fin 34)) v = 1 := fun v ↦ by
    rw [pow_zero, Matrix.one_mulVec, onesVec_apply]
  have h1 : ∀ v : Fin 34, (v : ℕ) ≤ 31 →
      (pgMat 34 ^ 1 *ᵥ onesVec (Fin 34)) v = if (v : ℕ) = 0 then 1 else 2 := fun v hv ↦ by
    rw [pow_one, pathGraph_mulVec_onesVec_one hn2 v]
    by_cases hv0 : (v : ℕ) = 0
    · rw [ite_eq_left (Or.inl hv0), ite_eq_left hv0]
    · rw [ite_eq_right (by omega), ite_eq_right hv0]
  have h2 : ∀ v : Fin 34, (v : ℕ) ≤ 31 → (pgMat 34 ^ 2 *ᵥ onesVec (Fin 34)) v =
      if (v : ℕ) = 0 then 2 else if (v : ℕ) = 1 then 3 else 4 :=
    fun v hv ↦ pathGraph_mulVec_onesVec_two_left hn4 v (by omega)
  have hsym : ∀ a b : ℕ, ∀ v v' : Fin 34, (v : ℕ) + (v' : ℕ) = 33 →
      (pgMat 34 ^ a *ᵥ onesVec (Fin 34)) v * (pgMat 34 ^ b *ᵥ onesVec (Fin 34)) v =
        (pgMat 34 ^ a *ᵥ onesVec (Fin 34)) v' * (pgMat 34 ^ b *ᵥ onesVec (Fin 34)) v' :=
    fun a b v v' hvv ↦ by
      rw [pathGraph_open_mirror_val 34 a v v' hvv, pathGraph_open_mirror_val 34 b v v' hvv]
  interval_cases k
  · simp [pgMat]
  · rw [show (1 : ℕ) = 0 + 1 by rfl, walkSum_eq_sum_mulVec_onesVec (SimpleGraph.pathGraph 34) 0 1,
      sum_fin_split_mirror (n := 34) (L := 2) (M := 30) rfl _ (hsym 0 1)]
    have hc : ∑ j : Fin 30, (pgMat 34 ^ 0 *ᵥ onesVec (Fin 34)) ⟨2 + j.1, by omega⟩ *
        (pgMat 34 ^ 1 *ᵥ onesVec (Fin 34)) ⟨2 + j.1, by omega⟩ = 30 * 2 := by
      trans ∑ _ : Fin 30, (2 : ℤ)
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [h0, h1 _ (by dsimp; omega), ite_eq_right (by dsimp; omega)]; norm_num
      · simp
    rw [Fin.sum_univ_two, h0, h0, h1 _ (by decide), h1 _ (by decide), hc]; norm_num
  · rw [show (2 : ℕ) = 1 + 1 by rfl, walkSum_eq_sum_mulVec_onesVec (SimpleGraph.pathGraph 34) 1 1,
      sum_fin_split_mirror (n := 34) (L := 2) (M := 30) rfl _ (hsym 1 1)]
    have hc : ∑ j : Fin 30, (pgMat 34 ^ 1 *ᵥ onesVec (Fin 34)) ⟨2 + j.1, by omega⟩ *
        (pgMat 34 ^ 1 *ᵥ onesVec (Fin 34)) ⟨2 + j.1, by omega⟩ = 30 * 4 := by
      trans ∑ _ : Fin 30, (4 : ℤ)
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [h1 _ (by dsimp; omega), ite_eq_right (by dsimp; omega)]; norm_num
      · simp
    rw [Fin.sum_univ_two, h1 _ (by decide), h1 _ (by decide), hc]; norm_num
  · rw [show (3 : ℕ) = 1 + 2 by rfl, walkSum_eq_sum_mulVec_onesVec (SimpleGraph.pathGraph 34) 1 2,
      sum_fin_split_mirror (n := 34) (L := 2) (M := 30) rfl _ (hsym 1 2)]
    have hc : ∑ j : Fin 30, (pgMat 34 ^ 1 *ᵥ onesVec (Fin 34)) ⟨2 + j.1, by omega⟩ *
        (pgMat 34 ^ 2 *ᵥ onesVec (Fin 34)) ⟨2 + j.1, by omega⟩ = 30 * 8 := by
      trans ∑ _ : Fin 30, (8 : ℤ)
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [h1 _ (by dsimp; omega), h2 _ (by dsimp; omega), ite_eq_right (by dsimp; omega),
          ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]; norm_num
      · simp
    rw [Fin.sum_univ_two, h1 _ (by decide), h1 _ (by decide),
      h2 _ (by decide), h2 _ (by decide), hc]; norm_num

private lemma isLiftGraphTypeII_path_union_three_aux (m : ℕ) (hm : m = 5) :
    IsLiftGraphTypeII (SimpleGraph.pathGraph 2 ⊕g
      graphCopies (2 ^ m - 1) (SimpleGraph.pathGraph (2 + 2 ^ m))) 3 := by
  subst hm; rw [isLiftGraphTypeII_def]
  let G := SimpleGraph.pathGraph 2 ⊕g graphCopies 31 (SimpleGraph.pathGraph 34)
  have hwalk_eq : ∀ k ≤ 3, walkSum (G.toDigraph.adjMatrix ℤ) k =
      2 + 31 * (if k = 0 then 34 else if k = 1 then 66 else if k = 2 then 130 else 256) := by
    intro k hk; dsimp [G]
    rw [walkSum_adjMatrix_sum, walkSum_graphCopies, walkSum_pathGraph_two,
      walkSum_pathGraph_thirty_four k hk]; rfl
  have h2a : ∀ k ∈ Icc 0 3, walkSum (G.toDigraph.adjMatrix ℤ) k ≡
      (if k = 3 then 2 else 0) [ZMOD (2 : ℤ) ^ (3 + 2 - k)] := by
    intro k hk; rcases mem_Icc.mp hk with ⟨_, hk3⟩
    rw [hwalk_eq k hk3]; interval_cases k <;> decide
  refine ⟨h2a, ?_⟩
  have htr : ∀ k ∈ Icc 1 3, (2 : ℤ) ^ 5 ∣ ((G.toDigraph.adjMatrix ℤ ^ k).trace) := by
    intro k hk; rcases mem_Icc.mp hk with ⟨hk1, hk3⟩
    interval_cases k
    · dsimp [G]; rw [trace_adjMatrix_sum_pow, trace_graphCopies_pow,
        trace_pathGraph_pow_of_odd _ (by decide), trace_pathGraph_pow_of_odd _ (by decide)]; simp
    · rw [trace_adjMatrix_sq_eq_walkSum_one, hwalk_eq 1 (by decide)]; decide
    · dsimp [G]; rw [trace_adjMatrix_sum_pow, trace_graphCopies_pow,
        trace_pathGraph_pow_of_odd _ (by decide), trace_pathGraph_pow_of_odd _ (by decide)]; simp
  have hwalk2 : (2 : ℤ) ^ 2 ∣ walkSum (G.toDigraph.adjMatrix ℤ) ((3 + 1) / 2) := by
    rw [show (3 + 1) / 2 = 2 by decide, hwalk_eq 2 (by decide)]; decide
  have hm_eq : (5 : ℕ) = 3 + 1 + padicValNat 2 (3 : ℕ).factorial := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge := padicValNat_two_factorial_three
    have hlt : padicValNat 2 (3 : ℕ).factorial < 2 := by
      rw [Nat.padicValNat_def, ← not_le, ← multiplicity_dvd_iff_le (Nat.factorial_ne_zero 3)]
      decide
    omega
  exact liftTypeII_coeff_of_odd G (by decide) (by decide) hm_eq hwalk2 htr

private lemma isLiftGraphTypeII_path_union_three :
    let m := 3 + 1 + padicValNat 2 (3 : ℕ).factorial
    IsLiftGraphTypeII (SimpleGraph.pathGraph (3 - 1) ⊕g
      graphCopies (2 ^ m - 1) (SimpleGraph.pathGraph (3 - 1 + 2 ^ m))) 3 := by
  have hm_eq : 3 + 1 + padicValNat 2 (3 : ℕ).factorial = 5 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge := padicValNat_two_factorial_three
    have hlt : padicValNat 2 (3 : ℕ).factorial < 2 := by
      rw [Nat.padicValNat_def, ← not_le, ← multiplicity_dvd_iff_le (Nat.factorial_ne_zero 3)]
      decide
    omega
  exact isLiftGraphTypeII_path_union_three_aux _ hm_eq

private lemma pathUnion_even_walkSum {f m : ℕ} (hf : 2 ≤ f) (hm : 2 * f + 2 ≤ m) :
    ∀ k ∈ Icc 0 (2 * f),
      walkSum ((SimpleGraph.pathGraph (2 * f - 1) ⊕g
        graphCopies (2 ^ m - 1)
          (SimpleGraph.pathGraph (2 * f - 1 + 2 ^ m))).toDigraph.adjMatrix ℤ) k ≡
        (if k = 2 * f then 2 else 0) [ZMOD (2 : ℤ) ^ (2 * f + 2 - k)] := by
  have h12m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  intro k hk; rw [mem_Icc] at hk
  let a := k / 2; let b := (k + 1) / 2
  have hab : a + b = k := by omega
  have ha_le : a ≤ f := by omega
  have hb_le : b ≤ f := by omega
  have hpow_dvd : (2 : ℤ) ^ (2 * f + 2 - k) ∣ (2 : ℤ) ^ m := pow_dvd_pow 2 (by omega)
  have hwalk_k := (walkSum_pathUnion_mod (2 * f - 1) m k).of_dvd hpow_dvd
  let o₁ (t : ℕ) (v : Fin (2 * f - 1)) : ℤ := (pgMat (2 * f - 1) ^ t *ᵥ onesVec _) v
  let o₂ (t : ℕ) (v : Fin (2 * f - 1 + 2 ^ m)) : ℤ :=
    (pgMat (2 * f - 1 + 2 ^ m) ^ t *ᵥ onesVec _) v
  have hws1 : walkSum (pgMat (2 * f - 1)) k =
      2 * (∑ c : Fin (f - 1), o₁ a ⟨c.1, by omega⟩ * o₁ b ⟨c.1, by omega⟩) +
        o₁ a ⟨f - 1, by omega⟩ * o₁ b ⟨f - 1, by omega⟩ := by
    rw [← hab, walkSum_eq_sum_mulVec_onesVec]
    have hs := sum_fin_split_mirror (hn := (by omega : 2 * f - 1 = (f - 1) + 1 + (f - 1)))
      (fun v ↦ o₁ a v * o₁ b v) fun v v' hvv ↦ by
        simp only [o₁]; rw [pathGraph_open_mirror_val _ a v v' hvv,
          pathGraph_open_mirror_val _ b v v' hvv]
    rw [Fin.sum_univ_one] at hs; exact hs
  have hws2 : walkSum (pgMat (2 * f - 1 + 2 ^ m)) k =
      2 * (∑ c : Fin (f - 1), o₂ a ⟨c.1, by omega⟩ * o₂ b ⟨c.1, by omega⟩) +
        2 * (o₂ a ⟨f - 1, by omega⟩ * o₂ b ⟨f - 1, by omega⟩) +
        ∑ j : Fin (2 ^ m - 1),
          o₂ a ⟨(f - 1) + 1 + j.1, by omega⟩ * o₂ b ⟨(f - 1) + 1 + j.1, by omega⟩ := by
    rw [← hab, walkSum_eq_sum_mulVec_onesVec]
    exact sum_fin_split_mirror_two
      (hn := (by omega : 2 * f - 1 + 2 ^ m = (f - 1) + (1 + (2 ^ m - 1) + 1) + (f - 1)))
      (fun w ↦ o₂ a w * o₂ b w) fun w w' hww ↦ by
        simp only [o₂]; rw [pathGraph_open_mirror_val _ a w w' (by omega),
          pathGraph_open_mirror_val _ b w w' (by omega)]
  have hmatch :
      (∑ c : Fin (f - 1), o₁ a ⟨c.1, by omega⟩ * o₁ b ⟨c.1, by omega⟩) =
        ∑ c : Fin (f - 1), o₂ a ⟨c.1, by omega⟩ * o₂ b ⟨c.1, by omega⟩ := by
    refine sum_congr rfl fun c _ ↦ ?_; have hc := c.isLt; simp only [o₁, o₂, pgMat]
    rw [walk_of_odd_path_graph_ii (m := m) hf (isCCentral_fin_left (by omega) c.1 (by omega))
        (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega) ha_le,
      walk_of_odd_path_graph_ii (m := m) hf (isCCentral_fin_left (by omega) c.1 (by omega))
        (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega) hb_le]
  have hcent := sum_free_open_center (n := 2 * f - 1 + 2 ^ m) (L := f) (M := 2 ^ m - 1)
    (a := a) (b := b) (by omega) (by omega) ha_le hb_le (fun j ↦ by have := j.isLt; omega)
  have hcent' :
      (∑ j : Fin (2 ^ m - 1),
          o₂ a ⟨(f - 1) + 1 + j.1, by omega⟩ * o₂ b ⟨(f - 1) + 1 + j.1, by omega⟩) =
        ((2 ^ m - 1 : ℕ) : ℤ) * (2 : ℤ) ^ k := by
    conv_rhs => rw [← hab]
    convert hcent using 2 with j _
    simp only [o₂]; congr 2 <;> exact Fin.ext (by dsimp; omega)
  rw [hws1, hws2, hmatch, hcent'] at hwalk_k
  set S := 2 * ∑ c : Fin (f - 1), o₂ a ⟨c.1, by omega⟩ * o₂ b ⟨c.1, by omega⟩
  have h2m_sub : ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - 1 := by zify [h12m]
  by_cases hke : k = 2 * f
  · subst hke; rw [ite_eq_left rfl]
    have ha_eq : a = f := by dsimp [a]; omega
    have hb_eq : b = f := by dsimp [b]; omega
    have hop := walk_of_odd_path_graph_i_open (m := m) hf
      (isCCentral_fin_left (by omega) (f - 1) (by omega))
      (isCCentral_fin_left (by omega) (f - 1) (by omega))
    simp only [o₁, o₂, pgMat] at hwalk_k; rw [ha_eq, hb_eq, hop.1, hop.2, h2m_sub] at hwalk_k
    have hsq : (2 : ℤ) ^ (2 * f) = (2 : ℤ) ^ f * (2 : ℤ) ^ f := by rw [← pow_add, two_mul]
    rw [show (S + ((2 : ℤ) ^ f - 2) * ((2 : ℤ) ^ f - 2)) - (S + 2 * (((2 : ℤ) ^ f - 1) *
        ((2 : ℤ) ^ f - 1)) + ((2 : ℤ) ^ m - 1) * (2 : ℤ) ^ (2 * f)) =
        2 - (2 : ℤ) ^ m * (2 : ℤ) ^ (2 * f) by rw [hsq]; ring] at hwalk_k
    refine hwalk_k.trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show 2 - (2 - (2 : ℤ) ^ m * (2 : ℤ) ^ (2 * f)) =
      (2 : ℤ) ^ m * (2 : ℤ) ^ (2 * f) by ring]
    exact dvd_mul_of_dvd_left hpow_dvd _
  · rw [ite_eq_right hke]
    by_cases hke1 : k = 2 * f - 1
    · subst hke1
      have ha_eq : a = f - 1 := by dsimp [a]; omega
      have hb_eq : b = f := by dsimp [b]; omega
      have hop := walk_of_odd_path_graph_i_open (m := m) hf
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
      simp only [o₁, o₂, pgMat] at hwalk_k
      rw [ha_eq, hb_eq,
        free_walk_of_path_graph_open (n := 2 * f - 1) (c := f - 1) (k := f - 1)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) (le_refl _),
        free_walk_of_path_graph_open (n := 2 * f - 1 + 2 ^ m) (c := f - 1) (k := f - 1)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) (le_refl _),
        hop.1, hop.2, h2m_sub] at hwalk_k
      have hpowf : (2 : ℤ) ^ (2 * f - 1) = (2 : ℤ) ^ (f - 1) * (2 : ℤ) ^ f := by
        rw [← pow_add]; congr 1; omega
      rw [show (S + (2 : ℤ) ^ (f - 1) * ((2 : ℤ) ^ f - 2)) - (S + 2 * ((2 : ℤ) ^ (f - 1) *
          ((2 : ℤ) ^ f - 1)) + ((2 : ℤ) ^ m - 1) * (2 : ℤ) ^ (2 * f - 1)) =
          -((2 : ℤ) ^ m * (2 : ℤ) ^ (2 * f - 1)) by rw [hpowf]; ring] at hwalk_k
      exact hwalk_k.trans (Int.modEq_zero_iff_dvd.mpr
        (dvd_neg.mpr (dvd_mul_of_dvd_left hpow_dvd _)))
    · have hk_le2 : k ≤ 2 * f - 2 := by omega
      have ha_le1 : a ≤ f - 1 := by dsimp [a]; omega
      have hb_le1 : b ≤ f - 1 := by dsimp [b]; omega
      simp only [o₁, o₂, pgMat] at hwalk_k
      rw [free_walk_of_path_graph_open (n := 2 * f - 1) (c := f - 1) (k := a)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) ha_le1,
        free_walk_of_path_graph_open (n := 2 * f - 1) (c := f - 1) (k := b)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) hb_le1,
        free_walk_of_path_graph_open (n := 2 * f - 1 + 2 ^ m) (c := f - 1) (k := a)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) ha_le1,
        free_walk_of_path_graph_open (n := 2 * f - 1 + 2 ^ m) (c := f - 1) (k := b)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) hb_le1,
        h2m_sub] at hwalk_k
      rw [show (S + (2 : ℤ) ^ a * (2 : ℤ) ^ b) - (S + 2 * ((2 : ℤ) ^ a * (2 : ℤ) ^ b) +
          ((2 : ℤ) ^ m - 1) * (2 : ℤ) ^ k) =
          -((2 : ℤ) ^ m * (2 : ℤ) ^ k) by rw [← pow_add, hab]; ring] at hwalk_k
      exact hwalk_k.trans (Int.modEq_zero_iff_dvd.mpr
        (dvd_neg.mpr (dvd_mul_of_dvd_left hpow_dvd _)))

private lemma pathUnion_even_trace {f m : ℕ} (hf : 2 ≤ f) :
    ∀ k ∈ Icc 1 (2 * f + 1),
      (2 : ℤ) ^ m ∣
        (((SimpleGraph.pathGraph (2 * f - 1) ⊕g
          graphCopies (2 ^ m - 1)
            (SimpleGraph.pathGraph (2 * f - 1 + 2 ^ m))).toDigraph.adjMatrix ℤ ^ k).trace) := by
  have h12m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  intro k hk; rw [mem_Icc] at hk
  by_cases hodd : Odd k
  · rw [trace_adjMatrix_sum_pow, trace_graphCopies_pow]
    change (2 : ℤ) ^ m ∣ (pgMat (2 * f - 1) ^ k).trace +
      ((2 ^ m - 1 : ℕ) : ℤ) * (pgMat (2 * f - 1 + 2 ^ m) ^ k).trace
    rw [trace_pathGraph_pow_of_odd _ hodd, trace_pathGraph_pow_of_odd _ hodd]; simp
  · have hk_le : k ≤ 2 * f := by rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
    let d₁ (v : Fin (2 * f - 1)) : ℤ := (pgMat (2 * f - 1) ^ k) v v
    let d₂ (w : Fin (2 * f - 1 + 2 ^ m)) : ℤ := (pgMat (2 * f - 1 + 2 ^ m) ^ k) w w
    have htr1 : (pgMat (2 * f - 1) ^ k).trace =
        2 * (∑ c : Fin (f - 1), d₁ ⟨c.1, by omega⟩) + d₁ ⟨f - 1, by omega⟩ := by
      rw [Matrix.trace]
      have hs := sum_fin_split_mirror (hn := (by omega : 2 * f - 1 = (f - 1) + 1 + (f - 1)))
        d₁ fun v v' hvv ↦ pathGraph_closed_mirror_val _ k v v' hvv
      rw [Fin.sum_univ_one] at hs; exact hs
    have htr2 : (pgMat (2 * f - 1 + 2 ^ m) ^ k).trace =
        2 * (∑ c : Fin (f - 1), d₂ ⟨c.1, by omega⟩) + 2 * d₂ ⟨f - 1, by omega⟩ +
          ∑ j : Fin (2 ^ m - 1), d₂ ⟨(f - 1) + 1 + j.1, by omega⟩ := by
      rw [Matrix.trace]
      exact sum_fin_split_mirror_two
        (hn := (by omega : 2 * f - 1 + 2 ^ m = (f - 1) + (1 + (2 ^ m - 1) + 1) + (f - 1)))
        d₂ fun w w' hww ↦ pathGraph_closed_mirror_val _ k w w' (by omega)
    have hmatch :
        (∑ c : Fin (f - 1), d₁ ⟨c.1, by omega⟩) = ∑ c : Fin (f - 1), d₂ ⟨c.1, by omega⟩ := by
      refine sum_congr rfl fun c _ ↦ ?_; have hc := c.isLt; simp only [d₁, d₂, pgMat]
      by_cases hke : k = 2 * f
      · subst hke
        exact walk_of_odd_path_graph_iv (m := m) hf
          (isCCentral_fin_left (by omega) c.1 (by omega))
          (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega)
      · exact walk_of_odd_path_graph_iii (m := m) hf
          (isCCentral_fin_left (by omega) c.1 (by omega))
          (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega) (by omega)
    have hcent := sum_free_closed_center (n := 2 * f - 1 + 2 ^ m) (L := f) (M := 2 ^ m - 1)
      (k := k) (by omega) (by omega) hk_le hodd (fun j ↦ by have := j.isLt; omega)
    have hcent' : (∑ j : Fin (2 ^ m - 1), d₂ ⟨(f - 1) + 1 + j.1, by omega⟩) =
        ((2 ^ m - 1 : ℕ) : ℤ) * (k.choose (k / 2) : ℤ) := by
      convert hcent using 2 with j _; simp only [d₂]
      exact congrArg (fun w ↦ (pgMat (2 * f - 1 + 2 ^ m) ^ k) w w) (Fin.ext (by dsimp; omega))
    set S := 2 * ∑ c : Fin (f - 1), d₂ ⟨c.1, by omega⟩
    have h2m_sub : ((2 ^ m - 1 : ℕ) : ℤ) = (2 : ℤ) ^ m - 1 := by zify [h12m]
    have hdiff_mod : (pgMat (2 * f - 1) ^ k).trace - (pgMat (2 * f - 1 + 2 ^ m) ^ k).trace ≡
        0 [ZMOD (2 : ℤ) ^ m] := by
      rw [htr1, htr2, hmatch, hcent']
      by_cases hke : k = 2 * f
      · subst hke
        have hcl := walk_of_odd_path_graph_i_closed (m := m) hf
          (isCCentral_fin_left (by omega) (f - 1) (by omega))
          (isCCentral_fin_left (by omega) (f - 1) (by omega))
        simp only [d₁, d₂, pgMat]
        rw [hcl.1, hcl.2, show (2 * f) / 2 = f by omega, h2m_sub,
          show (S + (((2 * f).choose f : ℤ) - 2)) - (S + 2 * (((2 * f).choose f : ℤ) - 1) +
            ((2 : ℤ) ^ m - 1) * ((2 * f).choose f : ℤ)) =
            -((2 : ℤ) ^ m * ((2 * f).choose f : ℤ)) by ring]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr (dvd_mul_right _ _))
      · have hk_le2 : k ≤ 2 * f - 2 := by
          rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
        have hcl1 := free_walk_of_path_graph_closed (n := 2 * f - 1) (c := f - 1) (k := k)
          (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) (by omega)
        have hcl2 := free_walk_of_path_graph_closed (n := 2 * f - 1 + 2 ^ m) (c := f - 1)
          (k := k) (by omega) (isCCentral_fin_left (by omega) (f - 1) (by omega)) (by omega)
        rw [ite_eq_right hodd] at hcl1 hcl2; simp only [d₁, d₂, pgMat]
        rw [hcl1, hcl2, h2m_sub, show (S + (k.choose (k / 2) : ℤ)) - (S + 2 *
            (k.choose (k / 2) : ℤ) + ((2 : ℤ) ^ m - 1) * (k.choose (k / 2) : ℤ)) =
            -((2 : ℤ) ^ m * (k.choose (k / 2) : ℤ)) by ring]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr (dvd_mul_right _ _))
    exact Int.modEq_zero_iff_dvd.mp ((trace_pathUnion_mod (2 * f - 1) m k).trans hdiff_mod)

private lemma pathUnion_odd_walkSum {f m : ℕ} (hf : 2 ≤ f) (hm : 2 * f + 3 ≤ m) :
    ∀ k ∈ Icc 0 (2 * f + 1),
      walkSum ((SimpleGraph.pathGraph (2 * f) ⊕g
        graphCopies (2 ^ m - 1)
          (SimpleGraph.pathGraph (2 * f + 2 ^ m))).toDigraph.adjMatrix ℤ) k ≡
        (if k = 2 * f + 1 then 2 else 0) [ZMOD (2 : ℤ) ^ (2 * f + 1 + 2 - k)] := by
  have h12m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  intro k hk; rw [mem_Icc] at hk
  let a := k / 2; let b := (k + 1) / 2
  have hab : a + b = k := by omega
  have ha_le : a ≤ f := by omega
  have hb_le : b ≤ f + 1 := by omega
  have hpow_dvd : (2 : ℤ) ^ (2 * f + 1 + 2 - k) ∣ (2 : ℤ) ^ m := pow_dvd_pow 2 (by omega)
  have hwalk_k := (walkSum_pathUnion_mod (2 * f) m k).of_dvd hpow_dvd
  let o₁ (t : ℕ) (v : Fin (2 * f)) : ℤ := (pgMat (2 * f) ^ t *ᵥ onesVec _) v
  let o₂ (t : ℕ) (v : Fin (2 * f + 2 ^ m)) : ℤ := (pgMat (2 * f + 2 ^ m) ^ t *ᵥ onesVec _) v
  have hws1 : walkSum (pgMat (2 * f)) k =
      2 * (∑ c : Fin (f - 1), o₁ a ⟨c.1, by omega⟩ * o₁ b ⟨c.1, by omega⟩) +
        2 * (o₁ a ⟨f - 1, by omega⟩ * o₁ b ⟨f - 1, by omega⟩) := by
    rw [← hab, walkSum_eq_sum_mulVec_onesVec]
    have hs := sum_fin_split_mirror_two (L := f - 1) (K := 0)
      (by omega : 2 * f = (f - 1) + (1 + 0 + 1) + (f - 1))
      (fun v ↦ o₁ a v * o₁ b v) fun v v' hvv ↦ by
        simp only [o₁]; rw [pathGraph_open_mirror_val _ a v v' hvv,
          pathGraph_open_mirror_val _ b v v' hvv]
    rw [Fin.sum_univ_zero, add_zero] at hs; exact hs
  have hws2 : walkSum (pgMat (2 * f + 2 ^ m)) k =
      2 * (∑ c : Fin (f - 1), o₂ a ⟨c.1, by omega⟩ * o₂ b ⟨c.1, by omega⟩) +
        2 * (o₂ a ⟨f - 1, by omega⟩ * o₂ b ⟨f - 1, by omega⟩) +
        ∑ j : Fin (2 ^ m),
          o₂ a ⟨(f - 1) + 1 + j.1, by omega⟩ * o₂ b ⟨(f - 1) + 1 + j.1, by omega⟩ := by
    rw [← hab, walkSum_eq_sum_mulVec_onesVec]
    exact sum_fin_split_mirror_two
      (hn := (by omega : 2 * f + 2 ^ m = (f - 1) + (1 + 2 ^ m + 1) + (f - 1)))
      (fun w ↦ o₂ a w * o₂ b w) fun w w' hww ↦ by
        simp only [o₂]; rw [pathGraph_open_mirror_val _ a w w' (by omega),
          pathGraph_open_mirror_val _ b w w' (by omega)]
  have hmatch :
      (∑ c : Fin (f - 1), o₁ a ⟨c.1, by omega⟩ * o₁ b ⟨c.1, by omega⟩) =
        ∑ c : Fin (f - 1), o₂ a ⟨c.1, by omega⟩ * o₂ b ⟨c.1, by omega⟩ := by
    refine sum_congr rfl fun c _ ↦ ?_; have hc := c.isLt; simp only [o₁, o₂, pgMat]
    rw [walk_of_even_path_graph_ii (m := m) hf (isCCentral_fin_left (by omega) c.1 (by omega))
        (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega) (by omega) (by omega),
      walk_of_even_path_graph_ii (m := m) hf (isCCentral_fin_left (by omega) c.1 (by omega))
        (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega) (by omega) (by omega)]
  rw [hws1, hws2, hmatch] at hwalk_k
  set S := 2 * ∑ c : Fin (f - 1), o₂ a ⟨c.1, by omega⟩ * o₂ b ⟨c.1, by omega⟩
  by_cases hke : k = 2 * f + 1
  · subst hke; rw [ite_eq_left rfl]
    have ha_eq : a = f := by dsimp [a]; omega
    have hb_eq : b = f + 1 := by dsimp [b]; omega
    have hof : o₁ f ⟨f - 1, by omega⟩ = (2 : ℤ) ^ f - 1 := by
      have hodd := (walk_of_odd_path_graph_i_open (m := 0) (n := f) hf
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega))).2
      rw [pathGraph_mulVec_cast (show 2 * f - 1 + 2 ^ 0 = 2 * f by omega) _
        ⟨f - 1, by omega⟩ rfl] at hodd
      exact hodd
    have hof2 : o₂ f ⟨f - 1, by omega⟩ = (2 : ℤ) ^ f - 1 := by
      rw [← hof]; symm
      exact walk_of_even_path_graph_ii (m := m) (c := f - 1) (k := f) hf
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega)) (le_refl _) (by omega) (by omega)
    have hstep : o₁ (f + 1) ⟨f - 1, by omega⟩ + 1 = o₂ (f + 1) ⟨f - 1, by omega⟩ :=
      walk_of_even_path_graph_i (m := m) hf (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
    set C := ∑ j : Fin (2 ^ m),
      o₂ f ⟨(f - 1) + 1 + j.1, by omega⟩ * o₂ (f + 1) ⟨(f - 1) + 1 + j.1, by omega⟩
    have hcent_dvd : (4 : ℤ) ∣ C := by
      refine Finset.dvd_sum fun j _ ↦ ?_; have hj := j.isLt
      let w : Fin (2 * f + 2 ^ m) := ⟨(f - 1) + 1 + j.1, by omega⟩
      have hwc := isCCentral_fin_middle (by omega : 2 ≤ 2 * f + 2 ^ m) w
      have hcg : f ≤ min (w : ℕ) (2 * f + 2 ^ m - 1 - (w : ℕ)) := by dsimp [w]; omega
      simp only [o₂, pgMat]; rw [free_walk_of_path_graph_open (by omega) hwc hcg]
      exact dvd_mul_of_dvd_left
        (by rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by decide]; exact pow_dvd_pow 2 hf) _
    rw [ha_eq, hb_eq, hof, hof2, ← hstep] at hwalk_k
    rw [show (S + 2 * (((2 : ℤ) ^ f - 1) * o₁ (f + 1) ⟨f - 1, by omega⟩)) -
        (S + 2 * (((2 : ℤ) ^ f - 1) * (o₁ (f + 1) ⟨f - 1, by omega⟩ + 1)) + C) =
        -2 * ((2 : ℤ) ^ f - 1) - C by ring] at hwalk_k
    refine hwalk_k.trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show 2 * f + 1 + 2 - (2 * f + 1) = 2 by omega, show (2 : ℤ) ^ 2 = 4 by decide,
      show 2 - (-2 * ((2 : ℤ) ^ f - 1) - C) = 2 * (2 : ℤ) ^ f + C by ring]
    exact dvd_add (dvd_mul_of_dvd_right (by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by decide]; exact pow_dvd_pow 2 hf) 2) hcent_dvd
  · rw [ite_eq_right hke]
    have ha_le1 : a ≤ f := by dsimp [a]; omega
    have hb_le1 : b ≤ f := by dsimp [b]; omega
    have ha_eq : o₁ a ⟨f - 1, by omega⟩ = o₂ a ⟨f - 1, by omega⟩ :=
      walk_of_even_path_graph_ii (m := m) (c := f - 1) (k := a) hf
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega)) (le_refl _) (by omega) (by omega)
    have hb_eq : o₁ b ⟨f - 1, by omega⟩ = o₂ b ⟨f - 1, by omega⟩ :=
      walk_of_even_path_graph_ii (m := m) (c := f - 1) (k := b) hf
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega)) (le_refl _) (by omega) (by omega)
    have hcent := sum_free_open_center (n := 2 * f + 2 ^ m) (L := f) (M := 2 ^ m)
      (a := a) (b := b) (by omega) (by omega) ha_le1 hb_le1 (fun j ↦ by have := j.isLt; omega)
    have hcent' : (∑ j : Fin (2 ^ m), o₂ a ⟨(f - 1) + 1 + j.1, by omega⟩ *
        o₂ b ⟨(f - 1) + 1 + j.1, by omega⟩) = (2 : ℤ) ^ m * (2 : ℤ) ^ k := by
      conv_rhs => rw [← hab]
      push_cast at hcent ⊢; convert hcent using 2 with j _
      simp only [o₂]; congr 2 <;> exact Fin.ext (by dsimp; omega)
    rw [ha_eq, hb_eq, hcent'] at hwalk_k
    rw [show (S + 2 * (o₂ a ⟨f - 1, by omega⟩ * o₂ b ⟨f - 1, by omega⟩)) -
        (S + 2 * (o₂ a ⟨f - 1, by omega⟩ * o₂ b ⟨f - 1, by omega⟩) +
          (2 : ℤ) ^ m * (2 : ℤ) ^ k) =
        -((2 : ℤ) ^ m * (2 : ℤ) ^ k) by ring] at hwalk_k
    exact hwalk_k.trans (Int.modEq_zero_iff_dvd.mpr
      (dvd_neg.mpr (dvd_mul_of_dvd_left hpow_dvd _)))

private lemma pathUnion_odd_trace {f m : ℕ} (hf : 2 ≤ f) :
    ∀ k ∈ Icc 1 (2 * f + 1),
      (2 : ℤ) ^ m ∣
        (((SimpleGraph.pathGraph (2 * f) ⊕g
          graphCopies (2 ^ m - 1)
            (SimpleGraph.pathGraph (2 * f + 2 ^ m))).toDigraph.adjMatrix ℤ ^ k).trace) := by
  have h12m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  intro k hk; rw [mem_Icc] at hk
  by_cases hodd : Odd k
  · rw [trace_adjMatrix_sum_pow, trace_graphCopies_pow]
    change (2 : ℤ) ^ m ∣ (pgMat (2 * f) ^ k).trace +
      ((2 ^ m - 1 : ℕ) : ℤ) * (pgMat (2 * f + 2 ^ m) ^ k).trace
    rw [trace_pathGraph_pow_of_odd _ hodd, trace_pathGraph_pow_of_odd _ hodd]; simp
  · have hk_le : k ≤ 2 * f := by rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
    let d₁ (v : Fin (2 * f)) : ℤ := (pgMat (2 * f) ^ k) v v
    let d₂ (w : Fin (2 * f + 2 ^ m)) : ℤ := (pgMat (2 * f + 2 ^ m) ^ k) w w
    have htr1 : (pgMat (2 * f) ^ k).trace =
        2 * (∑ c : Fin (f - 1), d₁ ⟨c.1, by omega⟩) + 2 * d₁ ⟨f - 1, by omega⟩ := by
      rw [Matrix.trace]
      have hs := sum_fin_split_mirror_two (L := f - 1) (K := 0)
        (by omega : 2 * f = (f - 1) + (1 + 0 + 1) + (f - 1))
        d₁ fun v v' hvv ↦ pathGraph_closed_mirror_val _ k v v' hvv
      rw [Fin.sum_univ_zero, add_zero] at hs; exact hs
    have htr2 : (pgMat (2 * f + 2 ^ m) ^ k).trace =
        2 * (∑ c : Fin (f - 1), d₂ ⟨c.1, by omega⟩) + 2 * d₂ ⟨f - 1, by omega⟩ +
          ∑ j : Fin (2 ^ m), d₂ ⟨(f - 1) + 1 + j.1, by omega⟩ := by
      rw [Matrix.trace]
      exact sum_fin_split_mirror_two
        (hn := (by omega : 2 * f + 2 ^ m = (f - 1) + (1 + 2 ^ m + 1) + (f - 1)))
        d₂ fun w w' hww ↦ pathGraph_closed_mirror_val _ k w w' (by omega)
    have hmatch :
        (∑ c : Fin (f - 1), d₁ ⟨c.1, by omega⟩) = ∑ c : Fin (f - 1), d₂ ⟨c.1, by omega⟩ := by
      refine sum_congr rfl fun c _ ↦ ?_; have hc := c.isLt
      exact walk_of_even_path_graph_iii (m := m) (c := c.1) (k := k) hf
        (isCCentral_fin_left (by omega) c.1 (by omega))
        (isCCentral_fin_left (by omega) c.1 (by omega)) (by omega) (by omega)
    have hmid_match : d₁ ⟨f - 1, by omega⟩ = d₂ ⟨f - 1, by omega⟩ :=
      walk_of_even_path_graph_iii (m := m) (c := f - 1) (k := k) hf
        (isCCentral_fin_left (by omega) (f - 1) (by omega))
        (isCCentral_fin_left (by omega) (f - 1) (by omega)) (le_refl _) (by omega)
    have hcent := sum_free_closed_center (n := 2 * f + 2 ^ m) (L := f) (M := 2 ^ m)
      (k := k) (by omega) (by omega) hk_le hodd (fun j ↦ by have := j.isLt; omega)
    have hcent' : (∑ j : Fin (2 ^ m), d₂ ⟨(f - 1) + 1 + j.1, by omega⟩) =
        (2 : ℤ) ^ m * (k.choose (k / 2) : ℤ) := by
      push_cast at hcent ⊢; convert hcent using 2 with j _; simp only [d₂]
      exact congrArg (fun w ↦ (pgMat (2 * f + 2 ^ m) ^ k) w w) (Fin.ext (by dsimp; omega))
    set S := 2 * ∑ c : Fin (f - 1), d₂ ⟨c.1, by omega⟩
    have hdiff_mod : (pgMat (2 * f) ^ k).trace - (pgMat (2 * f + 2 ^ m) ^ k).trace ≡
        0 [ZMOD (2 : ℤ) ^ m] := by
      rw [htr1, htr2, hmatch, hmid_match, hcent',
        show (S + 2 * d₂ ⟨f - 1, by omega⟩) - (S + 2 * d₂ ⟨f - 1, by omega⟩ +
          (2 : ℤ) ^ m * (k.choose (k / 2) : ℤ)) =
          -((2 : ℤ) ^ m * (k.choose (k / 2) : ℤ)) by ring]
      exact Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr (dvd_mul_right _ _))
    exact Int.modEq_zero_iff_dvd.mp ((trace_pathUnion_mod (2 * f) m k).trans hdiff_mod)

/-- For every integer $e \ge 3$ and $m = e + 1 + \nu_2(e!)$,
$P_{e-1} \cup (2^m - 1) P_{e-1+2^m}$ is an $e$-lift graph of type II
(`\label{shift_graph_using_path}`). -/
theorem isLiftGraphTypeII_path_union {e : ℕ} (he : 3 ≤ e) :
    let m := e + 1 + padicValNat 2 e.factorial
    IsLiftGraphTypeII
      (SimpleGraph.pathGraph (e - 1) ⊕g
        graphCopies (2 ^ m - 1) (SimpleGraph.pathGraph (e - 1 + 2 ^ m)))
      e := by
  rcases Nat.even_or_odd' e with ⟨f, rfl | rfl⟩
  · have hf2 : 2 ≤ f := by omega
    have hfac : 3 ≤ padicValNat 2 (2 * f).factorial :=
      padicValNat_two_factorial_four.trans (padicValNat_two_factorial_mono (by omega : 4 ≤ 2 * f))
    rw [isLiftGraphTypeII_def, show 2 * f - 1 = 2 * f - 1 from rfl]
    refine ⟨pathUnion_even_walkSum hf2 (by omega),
      liftTypeII_coeff_of_even _ (by omega) ⟨f, by omega⟩ rfl (pathUnion_even_trace hf2)⟩
  · rcases eq_or_lt_of_le (show 1 ≤ f by omega) with rfl | hf2
    · exact isLiftGraphTypeII_path_union_three
    · have hfac : 3 ≤ padicValNat 2 (2 * f + 1).factorial :=
        padicValNat_two_factorial_four.trans
          (padicValNat_two_factorial_mono (by omega : 4 ≤ 2 * f + 1))
      let m := (2 * f + 1) + 1 + padicValNat 2 (2 * f + 1).factorial
      let G := SimpleGraph.pathGraph (2 * f) ⊕g
        graphCopies (2 ^ m - 1) (SimpleGraph.pathGraph (2 * f + 2 ^ m))
      have h2a := pathUnion_odd_walkSum (m := m) hf2 (by omega)
      have hwalk2 : (2 : ℤ) ^ 2 ∣ walkSum (G.toDigraph.adjMatrix ℤ) ((2 * f + 1 + 1) / 2) := by
        have hmod := h2a ((2 * f + 1 + 1) / 2) (mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [ite_eq_right (by omega), Int.modEq_zero_iff_dvd] at hmod
        exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmod
      rw [isLiftGraphTypeII_def, show 2 * f + 1 - 1 = 2 * f by omega]
      exact ⟨h2a, liftTypeII_coeff_of_odd G (by omega) ⟨f, rfl⟩ rfl hwalk2
        (pathUnion_odd_trace hf2)⟩

/-- Existence of an $e$-lift graph of type II on `Fin n` for every $e \ge 3$. -/
theorem exists_liftGraphTypeII {e : ℕ} (he : 3 ≤ e) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), IsLiftGraphTypeII G e := by
  let m := e + 1 + padicValNat 2 e.factorial
  let H := SimpleGraph.pathGraph (e - 1) ⊕g
    graphCopies (2 ^ m - 1) (SimpleGraph.pathGraph (e - 1 + 2 ^ m))
  have hH : IsLiftGraphTypeII H e := isLiftGraphTypeII_path_union he
  let φ := Fintype.equivFin (Fin (e - 1) ⊕ (Σ _ : Fin (2 ^ m - 1), Fin (e - 1 + 2 ^ m)))
  let G : SimpleGraph (Fin (Fintype.card _)) := SimpleGraph.comap φ.symm H
  let ψ : H ≃g G := { toEquiv := φ, map_rel_iff' := fun {u v} ↦ by simp [G] }
  exact ⟨_, G, isLiftGraphTypeII_of_iso ψ hH⟩

end Papers.arxiv_2511_08333

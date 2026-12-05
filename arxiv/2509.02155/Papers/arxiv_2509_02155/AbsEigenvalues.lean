module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02155.AdjacencySpectra

/-!
# ABS Eigenvalues of Regular Graphs and Classical Graph Families

Formalization of the atom--bond sum-connectivity ($ABS$) eigenvalue theorems and corollaries for
$r$-regular graphs, complete graphs $K_n$, cycle graphs $C_n$, complete bipartite graphs $K_{m,n}$,
and star graphs $S_n$ from Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and A. N. Bhavale,
*On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs*
(`arXiv:2509.02155v1`, Section 3, lines 500--535), proved under standard Lean axioms.

## Main declarations

- **Regular graphs**: `Papers.arxiv_2509_02155.absEigenvalues_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.absEigenvalues_of_connected_isRegularOfDegree`.
- **Complete graph $K_n$**: `Papers.arxiv_2509_02155.absMatrix_completeGraph`,
  `Papers.arxiv_2509_02155.absCharpoly_completeGraph`,
  `Papers.arxiv_2509_02155.roots_absCharpoly_completeGraph`,
  `Papers.arxiv_2509_02155.absEigenvalues_completeGraph_zero`,
  `Papers.arxiv_2509_02155.absEigenvalues_completeGraph_of_pos`.
- **Cycle graph $C_n$**: `Papers.arxiv_2509_02155.isRegularOfDegree_cycleGraph_two`,
  `Papers.arxiv_2509_02155.absMatrix_cycleGraph`,
  `Papers.arxiv_2509_02155.absEigenvalues_cycleGraph_eq_mul_adjEigenvalues`,
  `Papers.arxiv_2509_02155.absCharpoly_cycleGraph`,
  `Papers.arxiv_2509_02155.roots_absCharpoly_cycleGraph`,
  `Papers.arxiv_2509_02155.roots_absCharpoly_cycleGraph_two_ne_cos_formula`.
- **Complete bipartite graph $K_{m,n}$**:
  `Papers.arxiv_2509_02155.absCharpoly_completeBipartiteGraph`,
  `Papers.arxiv_2509_02155.roots_absCharpoly_completeBipartiteGraph`,
  `Papers.arxiv_2509_02155.absEigenvalues_completeBipartiteGraph_zero`,
  `Papers.arxiv_2509_02155.absEigenvalues_completeBipartiteGraph_mid`,
  `Papers.arxiv_2509_02155.absEigenvalues_completeBipartiteGraph_last`.
- **Star graph $S_n$**: `Papers.arxiv_2509_02155.absMatrix_starGraph`,
  `Papers.arxiv_2509_02155.absCharpoly_starGraph`,
  `Papers.arxiv_2509_02155.roots_absCharpoly_starGraph`,
  `Papers.arxiv_2509_02155.absEigenvalues_starGraph_zero`,
  `Papers.arxiv_2509_02155.absEigenvalues_starGraph_mid`,
  `Papers.arxiv_2509_02155.absEigenvalues_starGraph_last`,
  `Papers.arxiv_2509_02155.absCharpoly_starGraph_one`,
  `Papers.arxiv_2509_02155.roots_absCharpoly_starGraph_one_ne_pair`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`, Section 3):
- Lines 500--506 (Theorem 3.5, $r$-regular $ABS$ eigenvalues):
  `absEigenvalues_of_isRegularOfDegree`, `absEigenvalues_of_connected_isRegularOfDegree`.
- Lines 507--512 (Corollary 3.6, $K_n$ $ABS$ eigenvalues): `absMatrix_completeGraph`,
  `absCharpoly_completeGraph`, `roots_absCharpoly_completeGraph`,
  `absEigenvalues_completeGraph_zero`, `absEigenvalues_completeGraph_of_pos`.
- Lines 513--520 (Corollary 3.7, $C_n$ $ABS$ eigenvalues): `isRegularOfDegree_cycleGraph_two`,
  `absMatrix_cycleGraph`, `absEigenvalues_cycleGraph_eq_mul_adjEigenvalues`,
  `absCharpoly_cycleGraph`, `roots_absCharpoly_cycleGraph`.
- Lines 522--527 (Theorem 3.8, $K_{m,n}$ $ABS$ eigenvalues):
  `absCharpoly_completeBipartiteGraph`, `roots_absCharpoly_completeBipartiteGraph`,
  `absEigenvalues_completeBipartiteGraph_zero`, `absEigenvalues_completeBipartiteGraph_mid`,
  `absEigenvalues_completeBipartiteGraph_last`.
- Lines 529--535 (Theorem 3.9, $S_n$ $ABS$ eigenvalues): `absMatrix_starGraph`,
  `absCharpoly_starGraph`, `roots_absCharpoly_starGraph`, `absEigenvalues_starGraph_zero`,
  `absEigenvalues_starGraph_mid`, `absEigenvalues_starGraph_last`, `absCharpoly_starGraph_one`.

## Boundary conventions

- In `main__1_.tex` (`arXiv:2509.02155v1`, Section 3, lines
  513--516), the cycle-graph $ABS$ eigenvalue formula $\mu_i = \sqrt{2} \cos(2\pi i / n)$ requires
  the standard simple-graph order condition `3 ≤ n`: `SimpleGraph.cycleGraph 2 = ⊤` ($K_2$) has
  $ABS$ eigenvalues $\{0, 0\}$ (`roots_absCharpoly_cycleGraph_two_ne_cos_formula`).
- In lines 529--531, `S_n` denotes the $n$-vertex star graph (per line 157); listing two extreme
  eigenvalues $\pm \sqrt{(n - 1)(n - 2)/n}$ plus $n - 2$ zeros requires `2 ≤ n`, as `S_1` has order
  `1` and a single eigenvalue `0` (`absCharpoly_starGraph_one`,
  `roots_absCharpoly_starGraph_one_ne_pair`).
-/

public section

open scoped Matrix Polynomial Finset InnerProductSpace

namespace Papers.arxiv_2509_02155

open SimpleGraph Polynomial

/-! ### Internal Spectral Helpers -/

private lemma fin_univ_val_succ (k : ℕ) :
    (Finset.univ : Finset (Fin (k + 1))).val =
      0 ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.succ := by
  simpa only [Finset.cons_val, Finset.map_val, Function.Embedding.coeFn_mk] using
    congrArg Finset.val (Fin.univ_succ (n := k))

private lemma fin_univ_val_castSucc (k : ℕ) :
    (Finset.univ : Finset (Fin (k + 1))).val =
      Fin.last k ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.castSucc := by
  have hset : (Finset.univ : Finset (Fin (k + 1))) =
      insert (Fin.last k) (Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) x
  have hnot : Fin.last k ∉ Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, not_exists]
    exact fun j ↦ (Fin.castSucc_lt_last j).ne
  rw [hset, Finset.insert_val_of_notMem hnot, Finset.map_val, Function.Embedding.coeFn_mk]

private lemma eq_of_antitone_of_multiset_map_eq {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f)
    (hg : Antitone g) (hmap : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  induction n with
  | zero => exact funext fun i ↦ i.elim0
  | succ n ih =>
    have h0 : f 0 = g 0 := by
      apply le_antisymm
      · obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp (hmap ▸
          Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_univ 0), rfl⟩)
        exact hj ▸ hg (Fin.zero_le j)
      · obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp (hmap.symm ▸
          Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_univ 0), rfl⟩)
        exact hi ▸ hf (Fin.zero_le i)
    have hmap_succ :
        Multiset.map (f ∘ Fin.succ) Finset.univ.val =
          Multiset.map (g ∘ Fin.succ) Finset.univ.val := by
      rw [fin_univ_val_succ, Multiset.map_cons, Multiset.map_cons, Multiset.map_map,
        Multiset.map_map, h0] at hmap
      exact (Multiset.cons_inj_right (g 0)).mp hmap
    have hsucc := ih (hf.comp_monotone (Fin.strictMono_succ).monotone)
      (hg.comp_monotone (Fin.strictMono_succ).monotone) hmap_succ
    exact funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsucc j) i

private lemma eigenvalues₀_eq_mul_of_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hEq : B = c • A) (i : Fin (Fintype.card ι)) :
    hB.eigenvalues₀ i = c * hA.eigenvalues₀ i := by
  have hanti : Antitone (fun k : Fin (Fintype.card ι) ↦ c * hA.eigenvalues₀ k) :=
    fun _ _ hjk ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hjk) hc
  have hB_roots : B.charpoly.roots = Multiset.map hB.eigenvalues₀ Finset.univ.val := by
    simpa using hB.roots_charpoly_eq_eigenvalues₀
  have hA_eig : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h1 : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
      simpa using hA.roots_charpoly_eq_eigenvalues
    have h2 : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
      simpa using hA.roots_charpoly_eq_eigenvalues₀
    exact h1.symm.trans h2
  have hroots : Multiset.map hB.eigenvalues₀ Finset.univ.val =
      Multiset.map (fun k : Fin (Fintype.card ι) ↦ c * hA.eigenvalues₀ k) Finset.univ.val := by
    rw [← hB_roots, hEq, hA.charpoly_smul_eq c]
    have hne : ∏ j : ι, (X - C (c * hA.eigenvalues j)) ≠ 0 :=
      (monic_prod_of_monic Finset.univ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
    rw [roots_prod _ _ hne]; simp only [roots_X_sub_C, Multiset.bind_singleton]
    have hmap1 : Multiset.map (fun j : ι ↦ c * hA.eigenvalues j) Finset.univ.val =
        Multiset.map (c * ·) (Multiset.map hA.eigenvalues Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [hmap1, hA_eig, Multiset.map_map]; rfl
  exact congrFun (eq_of_antitone_of_multiset_map_eq hB.eigenvalues₀_antitone hanti hroots) i

private lemma eq_three_val_of_antitone_of_multiset_map_eq {M N : ℕ} (hM : M = N) (hN : 2 ≤ N)
    {c : ℝ} (hc : 0 ≤ c) {f : Fin M → ℝ} (hf : Antitone f)
    (hmap : Multiset.map f Finset.univ.val = {c, -c} + Multiset.replicate (N - 2) 0) (i : Fin M) :
    f i = if i.val = 0 then c else if i.val < N - 1 then 0 else -c := by
  subst M; obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  let g : Fin (k + 2) → ℝ := fun j ↦ if j.val = 0 then c else if j.val < k + 1 then 0 else -c
  have hg : Antitone g := fun x y hxy ↦ by
    dsimp only [g]; split_ifs <;> first | linarith | omega
  have hg_map : Multiset.map g Finset.univ.val = {c, -c} + Multiset.replicate k 0 := by
    have hmid : (g ∘ Fin.succ) ∘ Fin.castSucc = fun _ : Fin k ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [g]
    rw [fin_univ_val_succ, Multiset.map_cons, Multiset.map_map, fin_univ_val_castSucc,
      Multiset.map_cons, Multiset.map_map, hmid, show g 0 = c by simp [g],
      show (g ∘ Fin.succ) (Fin.last k) = -c by simp [g]]; simp
  have hmap' : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
    simpa only [Nat.add_sub_cancel] using hmap.trans hg_map.symm
  exact congrFun (eq_of_antitone_of_multiset_map_eq hf hg hmap') i

private lemma roots_bipartite_factor (c : ℝ) (k : ℕ) :
    ((X - C c) * (X + C c) * X ^ k).roots = {c, -c} + Multiset.replicate k 0 := by
  have h1 : X - C c ≠ 0 := X_sub_C_ne_zero c
  have h2 : X + C c ≠ 0 := (monic_X_add_C c).ne_zero
  have h3 : (X : ℝ[X]) ^ k ≠ 0 := (monic_X_pow k).ne_zero
  rw [roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3), roots_mul (mul_ne_zero h1 h2),
    show X + C c = X - C (-c) by rw [map_neg, sub_neg_eq_add],
    roots_X_sub_C, roots_X_sub_C, roots_X_pow, Multiset.nsmul_singleton]; simp

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (μ : ι → ℝ) :
    (∏ i ∈ s, (X - C (μ i))).roots = s.val.map μ := by
  have hne : ∏ i ∈ s, (X - C (μ i)) ≠ 0 :=
    (monic_prod_of_monic s _ fun _ _ ↦ monic_X_sub_C _).ne_zero
  rw [roots_prod _ _ hne]; simp only [roots_X_sub_C, Multiset.bind_singleton]

private lemma charpoly_of_orthonormalBasis_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (μ : Fin n → ℝ)
    (heig : ∀ k : Fin n, M *ᵥ (b k).ofLp = μ k • (b k).ofLp) :
    M.charpoly = ∏ k : Fin n, (X - C (μ k)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (b k).ofLp i
  have hUtU : Uᵀ * U = 1 := by
    ext j k; have horth := orthonormal_iff_ite.mp b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, dotProduct,
      Matrix.one_apply] using horth
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hMU : M * U = U * Matrix.diagonal μ := by
    ext i k; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (μ k)] using congrFun (heig k) i
  have hconj : M = U * Matrix.diagonal μ * Uᵀ := by
    rw [← Matrix.mul_one M, ← hUUt, ← Matrix.mul_assoc, hMU]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-! ### 1. ABS Eigenvalues of Regular Graphs -/

/-- On an `r`-regular finite simple graph with `1 ≤ r`, `absEigenvalues G i =
(√(r² - r) / r) * G.adjEigenvalues i`. -/
theorem absEigenvalues_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    (i : Fin (Fintype.card V)) :
    absEigenvalues G i = (Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ)) * G.adjEigenvalues i := by
  rw [absEigenvalues_def, weightedAdjEigenvalues_def, adjEigenvalues_def]
  refine eigenvalues₀_eq_mul_of_eq_smul G.isHermitian_adjMatrix_real
    (G.isHermitian_weightedAdjMatrix absWeight absWeight_comm) (by positivity) ?_ i
  rw [← absMatrix_def]; exact absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree hreg hr

/-- On a connected `r`-regular finite simple graph of order `3 ≤ Fintype.card V`, `1 ≤ r` holds
automatically and `absEigenvalues G i = (√(r² - r) / r) * G.adjEigenvalues i`. -/
theorem absEigenvalues_of_connected_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree r) (i : Fin (Fintype.card V)) :
    absEigenvalues G i = (Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ)) * G.adjEigenvalues i := by
  have hr : 1 ≤ r := by
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj _ =>
      rw [← hreg u, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
  exact absEigenvalues_of_isRegularOfDegree hreg hr i

/-! ### 2. ABS Eigenvalues of Complete Graphs $K_n$ -/

private lemma regular_scale_pred_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 - ((n - 1 : ℕ) : ℝ)) / ((n - 1 : ℕ) : ℝ) =
      Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show ((n : ℝ) - 2) / ((n : ℝ) - 1) =
    (((n : ℝ) - 1) ^ 2 - ((n : ℝ) - 1)) / ((n : ℝ) - 1) ^ 2 by field_simp [hpos.ne']; ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hpos.le]

private lemma isRegularOfDegree_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  simpa only [Fintype.card_fin] using (IsRegularOfDegree.top (V := Fin n))

/-- For `2 ≤ n`, `absMatrix (⊤ : SimpleGraph (Fin n)) = √((n - 2)/(n - 1)) • A(K_n)`. -/
theorem absMatrix_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    absMatrix (⊤ : SimpleGraph (Fin n)) =
      Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) • (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ := by
  rw [absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree (isRegularOfDegree_top_fin n) (by omega),
    regular_scale_pred_eq hn]

/-- Largest $ABS$ eigenvalue of `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`). -/
theorem absEigenvalues_completeGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    absEigenvalues (⊤ : SimpleGraph (Fin n)) ⟨0, by simp; omega⟩ =
      ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  rw [absEigenvalues_of_isRegularOfDegree (isRegularOfDegree_top_fin n) (by omega),
    regular_scale_pred_eq hn, adjEigenvalues_completeGraph_zero (by omega), mul_comm]

/-- Remaining $ABS$ eigenvalues (`0 < i`) of `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`). -/
theorem absEigenvalues_completeGraph_of_pos {n : ℕ} (hn : 2 ≤ n)
    {i : Fin (Fintype.card (Fin n))} (hi : 0 < i.val) :
    absEigenvalues (⊤ : SimpleGraph (Fin n)) i = -Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  rw [absEigenvalues_of_isRegularOfDegree (isRegularOfDegree_top_fin n) (by omega),
    regular_scale_pred_eq hn, adjEigenvalues_completeGraph_of_pos hi, mul_neg_one]

/-- $ABS$ characteristic polynomial of `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`). -/
theorem absCharpoly_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    absCharpoly (⊤ : SimpleGraph (Fin n)) =
      (X - C (((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)))) *
        (X + C (Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)))) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [absCharpoly_def, absMatrix_def, charpoly_weightedAdjMatrix_top hn1 absWeight,
    absWeight_self, Nat.cast_sub hn1, Nat.cast_one, show ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 by ring]

/-- $ABS$ eigenvalue multiset of `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`). -/
theorem roots_absCharpoly_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (absCharpoly (⊤ : SimpleGraph (Fin n))).roots =
      {((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))} +
        Multiset.replicate (n - 1) (-Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))) := by
  have hn1 : 1 ≤ n := by omega
  rw [absCharpoly_def, absMatrix_def, roots_charpoly_weightedAdjMatrix_top hn1 absWeight,
    absWeight_self, Nat.cast_sub hn1, Nat.cast_one, show ((n : ℝ) - 1) - 1 = (n : ℝ) - 2 by ring]

/-! ### 3. ABS Eigenvalues of Cycle Graphs $C_n$ -/

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph hn

private lemma sqrt_two_sq_sub_two_div_two :
    Real.sqrt ((2 : ℝ) ^ 2 - (2 : ℝ)) / (2 : ℝ) = 1 / Real.sqrt 2 := by
  rw [show (2 : ℝ) ^ 2 - (2 : ℝ) = 2 by norm_num, div_eq_div_iff (by norm_num) (by positivity),
    one_mul, Real.mul_self_sqrt (by norm_num)]

/-- For `3 ≤ n`, `absMatrix (SimpleGraph.cycleGraph n) = (1 / √2) • A(C_n)`. -/
theorem absMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    absMatrix (cycleGraph n) = (1 / Real.sqrt 2) • (cycleGraph n).adjMatrix ℝ := by
  rw [absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree (isRegularOfDegree_cycleGraph_two hn)
    (by decide), Nat.cast_ofNat, sqrt_two_sq_sub_two_div_two]

/-- Ordered $ABS$ eigenvalues of `SimpleGraph.cycleGraph n` (`3 ≤ n`) via `1 / √2` scaling. -/
theorem absEigenvalues_cycleGraph_eq_mul_adjEigenvalues {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (Fintype.card (Fin n))) :
    absEigenvalues (cycleGraph n) i = (1 / Real.sqrt 2) * (cycleGraph n).adjEigenvalues i := by
  rw [absEigenvalues_of_isRegularOfDegree (isRegularOfDegree_cycleGraph_two hn) (by decide),
    Nat.cast_ofNat, sqrt_two_sq_sub_two_div_two]

/-- $ABS$ characteristic polynomial of `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
theorem absCharpoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    absCharpoly (cycleGraph n) =
      ∏ i : Fin n, (X - C (Real.sqrt 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)))) := by
  rw [absCharpoly_def]
  refine charpoly_of_orthonormalBasis_mulVec (absMatrix (cycleGraph n)) (cycleFourierBasis n)
    (fun i : Fin n ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ))) fun k ↦ ?_
  rw [absMatrix_cycleGraph hn, Matrix.smul_mulVec, adjMatrix_mulVec_cycleFourierBasis_cos hn,
    smul_smul]; congr 1
  rw [← mul_assoc, show (1 / Real.sqrt 2) * (2 : ℝ) = Real.sqrt 2 by
    rw [one_div_mul_eq_div, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]]

/-- $ABS$ eigenvalue multiset of `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
theorem roots_absCharpoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (absCharpoly (cycleGraph n)).roots = Finset.univ.val.map fun i : Fin n ↦
      Real.sqrt 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) := by
  rw [absCharpoly_cycleGraph hn, roots_prod_X_sub_C]

/-- On `n = 2`, `SimpleGraph.cycleGraph 2` equals `K_2` and has $ABS$ roots `{0, 0}`, not
`{√2 cos(2π i / 2) | i ∈ Fin 2} = {√2, -√2}`. -/
theorem roots_absCharpoly_cycleGraph_two_ne_cos_formula :
    (absCharpoly (cycleGraph 2)).roots ≠
      Finset.univ.val.map fun i : Fin 2 ↦
        Real.sqrt 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (2 : ℝ)) := by
  have hmat : absMatrix (cycleGraph 2) = absMatrix (⊤ : SimpleGraph (Fin 2)) := by
    ext i j; simp [absMatrix_apply, cycleGraph_two_eq_top]
  intro h
  have hmem : Real.sqrt 2 ∈ Finset.univ.val.map
      (fun i : Fin 2 ↦ Real.sqrt 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (2 : ℝ))) := by
    refine Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_univ 0), ?_⟩
    simp
  rw [← h, absCharpoly_def, hmat, ← absCharpoly_def,
    roots_absCharpoly_completeGraph (by decide)] at hmem
  norm_num at hmem

/-! ### 4. ABS Eigenvalues of Complete Bipartite Graphs $K_{m,n}$ -/

private lemma sqrt_mul_absWeight (m n : ℕ) :
    Real.sqrt ((m : ℝ) * (n : ℝ)) * absWeight (n : ℝ) (m : ℝ) =
      Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))) := by
  rw [absWeight_comm, absWeight_def, ← Real.sqrt_mul (by positivity), mul_div_assoc']

/-- $ABS$ characteristic polynomial of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem absCharpoly_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    absCharpoly (completeBipartiteGraph (Fin m) (Fin n)) =
      (X - C (Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))))) *
        (X + C (Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))))) *
        X ^ (m + n - 2) := by
  rw [Iso.absCharpoly_eq (completeBipartiteIsoMultipartite m n), absCharpoly_def, absMatrix_def,
    charpoly_weightedAdjMatrix_completeBipartiteFin hm hn absWeight absWeight_comm,
    sqrt_mul_absWeight]

/-- $ABS$ eigenvalue multiset of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem roots_absCharpoly_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (absCharpoly (completeBipartiteGraph (Fin m) (Fin n))).roots =
      {Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))),
        -Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ)))} +
        Multiset.replicate (m + n - 2) 0 := by
  rw [absCharpoly_completeBipartiteGraph hm hn, roots_bipartite_factor]

private lemma absEigenvalues_completeBipartiteGraph_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) :
    absEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) i =
      if i.val = 0 then
        Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ)))
      else if i.val < m + n - 1 then 0
      else -Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))) := by
  refine eq_three_val_of_antitone_of_multiset_map_eq (by simp) (by omega)
    (Real.sqrt_nonneg _) ?_ ?_ i
  · rw [absEigenvalues_def]
    exact (completeBipartiteGraph (Fin m) (Fin n)).weightedAdjEigenvalues_antitone absWeight
      absWeight_comm
  · rw [absEigenvalues_def,
      ← (completeBipartiteGraph (Fin m) (Fin n)).roots_charpoly_weightedAdjMatrix absWeight
        absWeight_comm, ← absMatrix_def, ← absCharpoly_def,
      roots_absCharpoly_completeBipartiteGraph hm hn]

/-- Largest $ABS$ eigenvalue of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem absEigenvalues_completeBipartiteGraph_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    absEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) ⟨0, by simp; omega⟩ =
      Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))) := by
  simpa using absEigenvalues_completeBipartiteGraph_eq hm hn ⟨0, by simp; omega⟩

/-- Interior zero $ABS$ eigenvalues (`0 < i < m + n - 1`) of $K_{m,n}$. -/
theorem absEigenvalues_completeBipartiteGraph_mid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    {i : Fin (Fintype.card (Fin m ⊕ Fin n))} (hi0 : 0 < i.val) (himn : i.val < m + n - 1) :
    absEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) i = 0 := by
  simpa [hi0.ne', himn] using absEigenvalues_completeBipartiteGraph_eq hm hn i

/-- Smallest $ABS$ eigenvalue of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem absEigenvalues_completeBipartiteGraph_last {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    absEigenvalues (completeBipartiteGraph (Fin m) (Fin n))
        ⟨Fintype.card (Fin m ⊕ Fin n) - 1, by simp; omega⟩ =
      -Real.sqrt ((m : ℝ) * (n : ℝ) * ((m : ℝ) + (n : ℝ) - 2) / ((m : ℝ) + (n : ℝ))) := by
  rw [absEigenvalues_completeBipartiteGraph_eq hm hn]; simp [show m + n - 1 ≠ 0 by omega]

/-! ### 5. ABS Eigenvalues of Star Graphs $S_n$ -/

/-- For `2 ≤ n`, `absMatrix (SimpleGraph.starGraph (⟨0, _⟩ : Fin n)) = √((n - 2)/n) • A(S_n)`. -/
theorem absMatrix_starGraph {n : ℕ} (hn : 2 ≤ n) :
    absMatrix (starGraph (⟨0, by omega⟩ : Fin n)) =
      Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) • (starGraph (⟨0, by omega⟩ : Fin n)).adjMatrix ℝ := by
  have hn1 : 1 ≤ n := by omega
  ext u v; rw [absMatrix_apply, Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
  split_ifs with hadj
  · rw [mul_one]
    obtain ⟨hne, rfl | rfl⟩ := starGraph_adj.mp hadj
    · rw [degree_starGraph_center, Fintype.card_fin, degree_starGraph_of_ne_center hne.symm,
        absWeight_def, Nat.cast_sub hn1, Nat.cast_one]; congr 1; ring
    · rw [degree_starGraph_of_ne_center hne, degree_starGraph_center, Fintype.card_fin,
        absWeight_def, Nat.cast_sub hn1, Nat.cast_one]; congr 1; ring
  · rw [mul_zero]

/-- $ABS$ characteristic polynomial of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem absCharpoly_starGraph {n : ℕ} (hn : 2 ≤ n) :
    absCharpoly (starGraph (⟨0, by omega⟩ : Fin n)) =
      (X - C (Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)))) *
        (X + C (Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)))) * X ^ (n - 2) := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj := Classical.decRel _
  have hn1 : 1 ≤ n := by omega
  rw [Iso.absCharpoly_eq (starGraphIsoCompleteBipartite hn1),
    absCharpoly_completeBipartiteGraph le_rfl (by omega : 1 ≤ n - 1)]
  have hrad : (1 : ℝ) * ((n - 1 : ℕ) : ℝ) * ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) - 2) /
      ((1 : ℝ) + ((n - 1 : ℕ) : ℝ)) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; congr 1 <;> ring
  rw [Nat.cast_one, hrad, show 1 + (n - 1) - 2 = n - 2 by omega]

/-- $ABS$ eigenvalue multiset of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem roots_absCharpoly_starGraph {n : ℕ} (hn : 2 ≤ n) :
    (absCharpoly (starGraph (⟨0, by omega⟩ : Fin n))).roots =
      {Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)),
        -Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ))} + Multiset.replicate (n - 2) 0 := by
  rw [absCharpoly_starGraph hn, roots_bipartite_factor]

private lemma absEigenvalues_starGraph_eq_smul {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (Fintype.card (Fin n))) :
    absEigenvalues (starGraph (⟨0, by omega⟩ : Fin n)) i =
      Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) *
        (starGraph (⟨0, by omega⟩ : Fin n)).adjEigenvalues i := by
  let S := starGraph (⟨0, by omega⟩ : Fin n)
  rw [absEigenvalues_def, weightedAdjEigenvalues_def, adjEigenvalues_def]
  refine eigenvalues₀_eq_mul_of_eq_smul S.isHermitian_adjMatrix_real
    (S.isHermitian_weightedAdjMatrix absWeight absWeight_comm) (Real.sqrt_nonneg _) ?_ i
  rw [← absMatrix_def]; exact absMatrix_starGraph hn

private lemma sqrt_star_mul_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) * Real.sqrt ((n : ℝ) - 1) =
      Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  rw [mul_comm, ← Real.sqrt_mul hn1, mul_div_assoc']

/-- Largest $ABS$ eigenvalue of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem absEigenvalues_starGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    absEigenvalues (starGraph (⟨0, by omega⟩ : Fin n)) ⟨0, by simp; omega⟩ =
      Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)) := by
  rw [absEigenvalues_starGraph_eq_smul hn, adjEigenvalues_starGraph_zero hn, sqrt_star_mul_eq hn]

/-- Interior zero $ABS$ eigenvalues (`0 < i < n - 1`) of $S_n$ (`2 ≤ n`). -/
theorem absEigenvalues_starGraph_mid {n : ℕ} (hn : 2 ≤ n) {i : Fin (Fintype.card (Fin n))}
    (hi0 : 0 < i.val) (hin : i.val < n - 1) :
    absEigenvalues (starGraph (⟨0, by omega⟩ : Fin n)) i = 0 := by
  rw [absEigenvalues_starGraph_eq_smul hn, adjEigenvalues_starGraph_mid hn hi0 hin, mul_zero]

/-- Smallest $ABS$ eigenvalue of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem absEigenvalues_starGraph_last {n : ℕ} (hn : 2 ≤ n) :
    absEigenvalues (starGraph (⟨0, by omega⟩ : Fin n))
        ⟨Fintype.card (Fin n) - 1, by simp; omega⟩ =
      -Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ)) := by
  rw [absEigenvalues_starGraph_eq_smul hn, adjEigenvalues_starGraph_last hn, mul_neg,
    sqrt_star_mul_eq hn]

/-- On `n = 1`, the `1`-vertex star graph `starGraph (0 : Fin 1)` has $ABS$ characteristic
polynomial `X`. -/
theorem absCharpoly_starGraph_one : absCharpoly (starGraph (0 : Fin 1)) = X := by
  rw [absCharpoly_def, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  simp

/-- On `n = 1`, `starGraph (0 : Fin 1)` has a single $ABS$ root `{0}`, not the `2`-element
multiset `{√((1 - 1)(1 - 2) / 1), -√((1 - 1)(1 - 2) / 1)}`. -/
theorem roots_absCharpoly_starGraph_one_ne_pair :
    (absCharpoly (starGraph (0 : Fin 1))).roots ≠
      {Real.sqrt (((1 : ℝ) - 1) * ((1 : ℝ) - 2) / (1 : ℝ)),
        -Real.sqrt (((1 : ℝ) - 1) * ((1 : ℝ) - 2) / (1 : ℝ))} := by
  intro h
  have hcard := congrArg Multiset.card h
  rw [absCharpoly_starGraph_one, roots_X] at hcard
  norm_num at hcard

end Papers.arxiv_2509_02155

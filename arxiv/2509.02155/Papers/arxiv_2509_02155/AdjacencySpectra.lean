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

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2509_02155.Defs

/-!
# Adjacency Characteristic Polynomials and Eigenvalues of Classical Graph Families

Formalization of the preliminary adjacency eigenvalue lemmas for complete graphs $K_n$, complete
bipartite graphs $K_{m,n}$, cycle graphs $C_n$, and star graphs $S_n$ from Sharad Barde, Ganesh
Mundhe, Mayur Kshirsagar, and A. N. Bhavale, *On the Characteristic polynomial of ABS Matrix and
ABS-Energy of Some Graphs* (`arXiv:2509.02155v1`, Section 3, Lemmas 3.1--3.4, lines 486--498),
proved under standard Lean axioms.

## Main declarations

- **Graph isomorphisms & Fourier eigenvectors**:
  `Papers.arxiv_2509_02155.completeBipartiteIsoMultipartite`,
  `Papers.arxiv_2509_02155.starGraphIsoCompleteBipartite`,
  `Papers.arxiv_2509_02155.adjMatrix_mulVec_cycleFourierBasis_cos`.
- **Complete graph $K_n$**: `Papers.arxiv_2509_02155.adjCharpoly_completeGraph`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_completeGraph`,
  `Papers.arxiv_2509_02155.adjEigenvalues_completeGraph_zero`,
  `Papers.arxiv_2509_02155.adjEigenvalues_completeGraph_of_pos`.
- **Complete bipartite graph $K_{m,n}$**:
  `Papers.arxiv_2509_02155.adjCharpoly_completeBipartiteGraph`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_completeBipartiteGraph`,
  `Papers.arxiv_2509_02155.adjEigenvalues_completeBipartiteGraph_zero`,
  `Papers.arxiv_2509_02155.adjEigenvalues_completeBipartiteGraph_mid`,
  `Papers.arxiv_2509_02155.adjEigenvalues_completeBipartiteGraph_last`.
- **Cycle graph $C_n$**: `Papers.arxiv_2509_02155.adjCharpoly_cycleGraph`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_cycleGraph`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_cycleGraph_Icc`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_cycleGraph_two`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_cycleGraph_two_ne_cos_formula`.
- **Star graph $S_n$**: `Papers.arxiv_2509_02155.adjCharpoly_starGraph`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_starGraph`,
  `Papers.arxiv_2509_02155.adjEigenvalues_starGraph_zero`,
  `Papers.arxiv_2509_02155.adjEigenvalues_starGraph_mid`,
  `Papers.arxiv_2509_02155.adjEigenvalues_starGraph_last`,
  `Papers.arxiv_2509_02155.adjCharpoly_starGraph_one`,
  `Papers.arxiv_2509_02155.roots_adjCharpoly_starGraph_one_ne_pair`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`, Section 3):
- Lines 486--488 (`\label{1}`, $K_n$ adjacency): `adjCharpoly_completeGraph`,
  `roots_adjCharpoly_completeGraph`, `adjEigenvalues_completeGraph_zero`,
  `adjEigenvalues_completeGraph_of_pos`.
- Lines 489--492 (`\label{2}`, $K_{m,n}$ adjacency): `adjCharpoly_completeBipartiteGraph`,
  `roots_adjCharpoly_completeBipartiteGraph`, `adjEigenvalues_completeBipartiteGraph_zero`,
  `adjEigenvalues_completeBipartiteGraph_mid`, `adjEigenvalues_completeBipartiteGraph_last`.
- Lines 493--495 (`\label{3}`, $C_n$ adjacency): `adjCharpoly_cycleGraph`,
  `roots_adjCharpoly_cycleGraph`, `roots_adjCharpoly_cycleGraph_Icc`.
- Lines 496--498 (`\label{4}`, $S_n$ adjacency): `adjCharpoly_starGraph`,
  `roots_adjCharpoly_starGraph`, `adjEigenvalues_starGraph_zero`,
  `adjEigenvalues_starGraph_mid`, `adjEigenvalues_starGraph_last`, `adjCharpoly_starGraph_one`.

## Boundary conventions

- In `main__1_.tex` (`arXiv:2509.02155v1`, Section 3, lines
  493--495), the cycle-graph eigenvalue formula $\lambda_i = 2 \cos(2\pi i / n)$
  requires the standard simple-graph order condition `3 ≤ n`: `SimpleGraph.cycleGraph 2 = ⊤` ($K_2$)
  has adjacency eigenvalues $\{1, -1\}$ rather than $\{-2, 2\}$
  (`roots_adjCharpoly_cycleGraph_two_ne_cos_formula`).
- In lines 496--498, `S_n` denotes the $n$-vertex star graph (per line 157); listing
  two extreme eigenvalues $\pm \sqrt{n - 1}$ plus $n - 2$ zeros requires `2 ≤ n`, as `S_1` has order
  `1` and a single eigenvalue `0` (`adjCharpoly_starGraph_one`,
  `roots_adjCharpoly_starGraph_one_ne_pair`).
-/

public section

open scoped Matrix Polynomial Finset InnerProductSpace

namespace Papers.arxiv_2509_02155

open SimpleGraph Polynomial

/-! ### Internal Spectral Helpers and Graph Isomorphisms -/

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

private lemma eq_two_val_of_antitone_of_multiset_map_eq {M n : ℕ} (hM : M = n) (hn : 1 ≤ n)
    {a b : ℝ} (hba : b ≤ a) {f : Fin M → ℝ} (hf : Antitone f)
    (hmap : Multiset.map f Finset.univ.val = {a} + Multiset.replicate (n - 1) b) (i : Fin M) :
    f i = if i.val = 0 then a else b := by
  subst M; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let g : Fin (k + 1) → ℝ := fun j ↦ if j.val = 0 then a else b
  have hg : Antitone g := fun x y hxy ↦ by
    dsimp only [g]; split_ifs <;> first | exact le_rfl | exact hba | omega
  have hg_map : Multiset.map g Finset.univ.val = {a} + Multiset.replicate k b := by
    rw [fin_univ_val_succ, Multiset.map_cons, Multiset.map_map,
      show g ∘ Fin.succ = fun _ : Fin k ↦ b from funext fun _ ↦ by simp [g],
      Multiset.singleton_add]; simp [g]
  have hmap' : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
    simpa only [Nat.add_sub_cancel] using hmap.trans hg_map.symm
  exact congrFun (eq_of_antitone_of_multiset_map_eq hf hg hmap') i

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

/-- Canonical graph isomorphism between `completeBipartiteGraph (Fin m) (Fin n)` and the
two-part `completeMultipartiteGraphFin ![m, n]`. -/
def completeBipartiteIsoMultipartite (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g completeMultipartiteGraphFin ![m, n] where
  toFun | .inl i => ⟨0, i⟩ | .inr j => ⟨1, j⟩
  invFun | ⟨0, i⟩ => .inl i | ⟨1, j⟩ => .inr j
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv s := by rcases s with ⟨k, _⟩; fin_cases k <;> rfl
  map_rel_iff' {x y} := by rcases x with _ | _ <;> rcases y with _ | _ <;> simp

/-- Canonical graph isomorphism $S_n \cong K_{1, n - 1}$ between the `n`-vertex star graph
`SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)` (`1 ≤ n`) and
`completeBipartiteGraph (Fin 1) (Fin (n - 1))`. -/
def starGraphIsoCompleteBipartite {n : ℕ} (hn : 1 ≤ n) :
    starGraph (⟨0, hn⟩ : Fin n) ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1)) where
  toFun v := if h : v.val = 0 then .inl ⟨0, Nat.zero_lt_one⟩
    else .inr ⟨v.val - 1, by have := v.isLt; omega⟩
  invFun | .inl _ => ⟨0, hn⟩ | .inr j => ⟨j.val + 1, by have := j.isLt; omega⟩
  left_inv v := by rcases v with ⟨val, _⟩; by_cases h : val = 0 <;> simp [h]; omega
  right_inv x := by
    rcases x with i | j
    · rw [Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]; simp
    · simp
  map_rel_iff' {u v} := by
    by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
    · simp [hv, show u = v from Fin.ext (hu.trans hv.symm)]
    · simp [hv, show u = ⟨0, hn⟩ from Fin.ext hu,
        show v ≠ ⟨0, hn⟩ from fun h ↦ hv (congrArg Fin.val h),
        show ⟨0, hn⟩ ≠ v from fun h ↦ hv (congrArg Fin.val h.symm)]
    · simp [hu, show v = ⟨0, hn⟩ from Fin.ext hv,
        show u ≠ ⟨0, hn⟩ from fun h ↦ hu (congrArg Fin.val h)]
    · simp [hu, hv, show u ≠ ⟨0, hn⟩ from fun h ↦ hu (congrArg Fin.val h),
        show v ≠ ⟨0, hn⟩ from fun h ↦ hv (congrArg Fin.val h)]

private lemma cycleFourierFreq_cos_eq {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  rw [cycleFourierFreq_apply]
  split_ifs with hk
  · rfl
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub k.isLt.le, show 2 * Real.pi * ((n : ℝ) - (k.val : ℝ)) / (n : ℝ) =
      2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (n : ℝ) by field_simp [hn_ne],
      ← Real.cos_neg, neg_sub, ← Real.cos_add_two_pi, sub_add_cancel]

/-- Action of the adjacency matrix of `SimpleGraph.cycleGraph n` (`3 ≤ n`) on the real Fourier
orthonormal basis `SimpleGraph.cycleFourierBasis n` with eigenvalue $2 \cos(2\pi k / n)$. -/
theorem adjMatrix_mulVec_cycleFourierBasis_cos {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (cycleGraph n).adjMatrix ℝ *ᵥ (cycleFourierBasis n k).ofLp =
      (2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) • (cycleFourierBasis n k).ofLp := by
  let c : ℝ := if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ)
    else Real.sqrt (2 / (n : ℝ))
  have hb : (cycleFourierBasis n k).ofLp = c • (cycleFourierVec n k).ofLp := by
    rw [cycleFourierBasis_apply]; rfl
  rw [hb, Matrix.mulVec_smul, adjMatrix_mulVec_cycleFourierVec hn k, cycleFourierFreq_cos_eq hn k,
    smul_comm]

private lemma adjEigenvalues_three_val {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} (hcard : Fintype.card V = N) (hN : 2 ≤ N)
    {c : ℝ} (hc : 0 ≤ c)
    (hr : (adjCharpoly G).roots = {c, -c} + Multiset.replicate (N - 2) 0)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i = if i.val = 0 then c else if i.val < N - 1 then 0 else -c :=
  eq_three_val_of_antitone_of_multiset_map_eq hcard hN hc G.adjEigenvalues_antitone
    (by rw [← G.roots_charpoly_adjMatrix_real, ← adjCharpoly_def, hr]) i

/-! ### 1. Adjacency Eigenvalues of Complete Graphs $K_n$ -/

/-- Adjacency characteristic polynomial of `⊤ : SimpleGraph (Fin n)` (`1 ≤ n`). -/
theorem adjCharpoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    adjCharpoly (⊤ : SimpleGraph (Fin n)) = (X - C ((n : ℝ) - 1)) * (X + C 1) ^ (n - 1) := by
  rw [adjCharpoly_def, ← (⊤ : SimpleGraph (Fin n)).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_top hn adjWeight, adjWeight_self, mul_one, Nat.cast_sub hn,
    Nat.cast_one]

/-- Adjacency eigenvalue multiset of `⊤ : SimpleGraph (Fin n)` (`1 ≤ n`). -/
theorem roots_adjCharpoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (adjCharpoly (⊤ : SimpleGraph (Fin n))).roots =
      {((n : ℝ) - 1)} + Multiset.replicate (n - 1) (-1) := by
  rw [adjCharpoly_def, ← (⊤ : SimpleGraph (Fin n)).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    roots_charpoly_weightedAdjMatrix_top hn adjWeight, adjWeight_self, mul_one, Nat.cast_sub hn,
    Nat.cast_one]

private lemma adjEigenvalues_completeGraph_eq {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (Fintype.card (Fin n))) :
    (⊤ : SimpleGraph (Fin n)).adjEigenvalues i = if i.val = 0 then (n : ℝ) - 1 else -1 := by
  have hle : (-1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  exact eq_two_val_of_antitone_of_multiset_map_eq (Fintype.card_fin n) hn hle
    (⊤ : SimpleGraph (Fin n)).adjEigenvalues_antitone
    (by rw [← (⊤ : SimpleGraph (Fin n)).roots_charpoly_adjMatrix_real, ← adjCharpoly_def,
      roots_adjCharpoly_completeGraph hn]) i

/-- Largest adjacency eigenvalue of `⊤ : SimpleGraph (Fin n)` (`1 ≤ n`). -/
theorem adjEigenvalues_completeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).adjEigenvalues ⟨0, by simp; omega⟩ = (n : ℝ) - 1 := by
  simpa using adjEigenvalues_completeGraph_eq hn ⟨0, by simp; omega⟩

/-- Remaining adjacency eigenvalues (`0 < i`) of `⊤ : SimpleGraph (Fin n)`. -/
theorem adjEigenvalues_completeGraph_of_pos {n : ℕ} {i : Fin (Fintype.card (Fin n))}
    (hi : 0 < i.val) : (⊤ : SimpleGraph (Fin n)).adjEigenvalues i = -1 := by
  have hn : 1 ≤ n := by have := i.isLt; simp at this; omega
  simpa [hi.ne'] using adjEigenvalues_completeGraph_eq hn i

/-! ### 2. Adjacency Eigenvalues of Complete Bipartite Graphs $K_{m,n}$ -/

/-- Adjacency characteristic polynomial of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem adjCharpoly_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    adjCharpoly (completeBipartiteGraph (Fin m) (Fin n)) =
      (X - C (Real.sqrt ((m : ℝ) * (n : ℝ)))) * (X + C (Real.sqrt ((m : ℝ) * (n : ℝ)))) *
        X ^ (m + n - 2) := by
  rw [adjCharpoly_def,
    ← (completeBipartiteGraph (Fin m) (Fin n)).weightedAdjMatrix_adjWeight_eq_adjMatrix,
    (completeBipartiteIsoMultipartite m n).charpoly_weightedAdjMatrix_eq adjWeight,
    charpoly_weightedAdjMatrix_completeBipartiteFin hm hn adjWeight adjWeight_comm,
    adjWeight_def, mul_one]

/-- Adjacency eigenvalue multiset of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem roots_adjCharpoly_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (adjCharpoly (completeBipartiteGraph (Fin m) (Fin n))).roots =
      {Real.sqrt ((m : ℝ) * (n : ℝ)), -Real.sqrt ((m : ℝ) * (n : ℝ))} +
        Multiset.replicate (m + n - 2) 0 := by
  rw [adjCharpoly_completeBipartiteGraph hm hn, roots_bipartite_factor]

/-- Largest adjacency eigenvalue of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem adjEigenvalues_completeBipartiteGraph_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues ⟨0, by simp; omega⟩ =
      Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  simpa using adjEigenvalues_three_val _ (by simp) (by omega) (Real.sqrt_nonneg _)
    (roots_adjCharpoly_completeBipartiteGraph hm hn) ⟨0, by simp; omega⟩

/-- Interior zero adjacency eigenvalues (`0 < i < m + n - 1`) of $K_{m,n}$. -/
theorem adjEigenvalues_completeBipartiteGraph_mid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    {i : Fin (Fintype.card (Fin m ⊕ Fin n))} (hi0 : 0 < i.val) (himn : i.val < m + n - 1) :
    (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues i = 0 := by
  simpa [hi0.ne', himn] using adjEigenvalues_three_val _ (by simp) (by omega) (Real.sqrt_nonneg _)
    (roots_adjCharpoly_completeBipartiteGraph hm hn) i

/-- Smallest adjacency eigenvalue of `completeBipartiteGraph (Fin m) (Fin n)`. -/
theorem adjEigenvalues_completeBipartiteGraph_last {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues
        ⟨Fintype.card (Fin m ⊕ Fin n) - 1, by simp; omega⟩ = -Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  rw [adjEigenvalues_three_val _ (by simp) (by omega) (Real.sqrt_nonneg _)
    (roots_adjCharpoly_completeBipartiteGraph hm hn)]; simp [show m + n - 1 ≠ 0 by omega]

/-! ### 3. Adjacency Eigenvalues of Cycle Graphs $C_n$ -/

/-- Adjacency characteristic polynomial of `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
theorem adjCharpoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    adjCharpoly (cycleGraph n) =
      ∏ i : Fin n, (X - C (2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)))) := by
  rw [adjCharpoly_def]
  exact charpoly_of_orthonormalBasis_mulVec ((cycleGraph n).adjMatrix ℝ) (cycleFourierBasis n)
    (fun i : Fin n ↦ 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)))
    (adjMatrix_mulVec_cycleFourierBasis_cos hn)

/-- Adjacency eigenvalue multiset of `SimpleGraph.cycleGraph n` (`3 ≤ n`), indexed by `Fin n`. -/
theorem roots_adjCharpoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (adjCharpoly (cycleGraph n)).roots =
      Finset.univ.val.map fun i : Fin n ↦ 2 * Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)) := by
  rw [adjCharpoly_cycleGraph hn, roots_prod_X_sub_C]

/-- Adjacency eigenvalue multiset of `SimpleGraph.cycleGraph n` (`3 ≤ n`), over `Finset.Icc 1 n`. -/
theorem roots_adjCharpoly_cycleGraph_Icc {n : ℕ} (hn : 3 ≤ n) :
    (adjCharpoly (cycleGraph n)).roots =
      (Finset.Icc 1 n).val.map fun i : ℕ ↦ 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)) := by
  let f : ℕ → ℝ := fun i ↦ 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ))
  rw [roots_adjCharpoly_cycleGraph hn]
  have huniv_map : (Finset.univ : Finset (Fin n)).val.map (fun i : Fin n ↦ f i.val) =
      (Finset.Ico 0 n).val.map f := by
    have hset : Finset.map ⟨Fin.val, Fin.val_injective⟩ (Finset.univ : Finset (Fin n)) =
        Finset.Ico 0 n := by
      ext k; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_Ico, zero_le]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hk ↦ ⟨⟨k, hk⟩, rfl⟩⟩
    have hval := congrArg Finset.val hset
    rw [Finset.map_val, Function.Embedding.coeFn_mk] at hval; rw [← hval, Multiset.map_map]; rfl
  have hIco : Finset.Ico 0 n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, zero_le, true_and]; omega
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hf0n : f 0 = f n := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [f]; rw [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
      mul_div_cancel_right₀ _ hn_ne, Real.cos_two_pi]
  rw [huniv_map, hIco, hIcc, Finset.insert_val_of_notMem (by simp),
    Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Multiset.map_cons, hf0n]

/-- On `n = 2`, `SimpleGraph.cycleGraph 2` equals `K_2` and has adjacency roots `{1, -1}`. -/
theorem roots_adjCharpoly_cycleGraph_two : (adjCharpoly (cycleGraph 2)).roots = {1, -1} := by
  have hadj : (cycleGraph 2).adjMatrix ℝ = (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ := by
    ext i j; simp [adjMatrix_apply, cycleGraph_two_eq_top]
  rw [adjCharpoly_def, hadj, ← adjCharpoly_def, roots_adjCharpoly_completeGraph (by decide)]
  norm_num

/-- Genuine-carrier `n = 2` counterexample showing `SimpleGraph.cycleGraph 2` does not have
adjacency eigenvalue multiset `{2 cos(2π i / 2) | i ∈ {1, 2}} = {-2, 2}`. -/
theorem roots_adjCharpoly_cycleGraph_two_ne_cos_formula :
    (adjCharpoly (cycleGraph 2)).roots ≠
      (Finset.Icc 1 2).val.map fun i : ℕ ↦ 2 * Real.cos (2 * Real.pi * (i : ℝ) / (2 : ℝ)) := by
  intro h
  have hmem : (2 : ℝ) ∈ (Finset.Icc 1 2).val.map
      (fun i : ℕ ↦ 2 * Real.cos (2 * Real.pi * (i : ℝ) / (2 : ℝ))) := by
    refine Multiset.mem_map.mpr ⟨2, Finset.mem_val.mpr (by decide), ?_⟩
    rw [Nat.cast_ofNat, mul_div_cancel_right₀ _ two_ne_zero, Real.cos_two_pi, mul_one]
  rw [← h, roots_adjCharpoly_cycleGraph_two] at hmem; norm_num at hmem

/-! ### 4. Adjacency Eigenvalues of Star Graphs $S_n$ -/

/-- Adjacency characteristic polynomial of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem adjCharpoly_starGraph {n : ℕ} (hn : 2 ≤ n) :
    adjCharpoly (starGraph (⟨0, by omega⟩ : Fin n)) =
      (X - C (Real.sqrt ((n : ℝ) - 1))) * (X + C (Real.sqrt ((n : ℝ) - 1))) * X ^ (n - 2) := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj := Classical.decRel _
  have hiso := (starGraphIsoCompleteBipartite (by omega : 1 ≤ n)).charpoly_adjMatrix_eq ℝ
  rw [adjCharpoly_def, hiso, ← adjCharpoly_def,
    adjCharpoly_completeBipartiteGraph le_rfl (by omega : 1 ≤ n - 1), Nat.cast_one, one_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show 1 + (n - 1) - 2 = n - 2 by omega]

/-- Adjacency eigenvalue multiset of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem roots_adjCharpoly_starGraph {n : ℕ} (hn : 2 ≤ n) :
    (adjCharpoly (starGraph (⟨0, by omega⟩ : Fin n))).roots =
      {Real.sqrt ((n : ℝ) - 1), -Real.sqrt ((n : ℝ) - 1)} + Multiset.replicate (n - 2) 0 := by
  rw [adjCharpoly_starGraph hn, roots_bipartite_factor]

/-- Largest adjacency eigenvalue of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem adjEigenvalues_starGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).adjEigenvalues ⟨0, by simp; omega⟩ =
      Real.sqrt ((n : ℝ) - 1) := by
  simpa using adjEigenvalues_three_val _ (Fintype.card_fin n) hn (Real.sqrt_nonneg _)
    (roots_adjCharpoly_starGraph hn) ⟨0, by simp; omega⟩

/-- Interior zero adjacency eigenvalues (`0 < i < n - 1`) of $S_n$ (`2 ≤ n`). -/
theorem adjEigenvalues_starGraph_mid {n : ℕ} (hn : 2 ≤ n) {i : Fin (Fintype.card (Fin n))}
    (hi0 : 0 < i.val) (hin : i.val < n - 1) :
    (starGraph (⟨0, by omega⟩ : Fin n)).adjEigenvalues i = 0 := by
  simpa [hi0.ne', hin] using adjEigenvalues_three_val _ (Fintype.card_fin n) hn (Real.sqrt_nonneg _)
    (roots_adjCharpoly_starGraph hn) i

/-- Smallest adjacency eigenvalue of `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`). -/
theorem adjEigenvalues_starGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).adjEigenvalues
        ⟨Fintype.card (Fin n) - 1, by simp; omega⟩ = -Real.sqrt ((n : ℝ) - 1) := by
  rw [adjEigenvalues_three_val _ (Fintype.card_fin n) hn (Real.sqrt_nonneg _)
    (roots_adjCharpoly_starGraph hn)]; simp [show n - 1 ≠ 0 by omega]

/-- On `n = 1`, the `1`-vertex star graph `starGraph (0 : Fin 1)` has adjacency characteristic
polynomial `X`. -/
theorem adjCharpoly_starGraph_one : adjCharpoly (starGraph (0 : Fin 1)) = X := by
  rw [adjCharpoly_def, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  simp

/-- On `n = 1`, `starGraph (0 : Fin 1)` has a single adjacency root `{0}`, not the `2`-element
multiset `{√(1 - 1), -√(1 - 1)}`. -/
theorem roots_adjCharpoly_starGraph_one_ne_pair :
    (adjCharpoly (starGraph (0 : Fin 1))).roots ≠
      {Real.sqrt ((1 : ℝ) - 1), -Real.sqrt ((1 : ℝ) - 1)} := by
  intro h
  have hcard := congrArg Multiset.card h
  rw [adjCharpoly_starGraph_one, roots_X] at hcard
  norm_num at hcard

end Papers.arxiv_2509_02155

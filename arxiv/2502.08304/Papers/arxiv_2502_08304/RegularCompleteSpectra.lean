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

public import Papers.arxiv_2502_08304.Defs
public import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Euler-Sombor Spectra of Regular, Complete, and Complete Bipartite Graphs

This module formalizes the adjacency and Euler-Sombor spectra of complete graphs $K_n$,
$r$-regular graphs, and complete bipartite graphs $K_{m,n}$ from Sections 2–3 of Sopan Bansode,
Sharad Barde, and Ganesh Mundhe, *On Euler-Sombor Energy of Graphs* (`arXiv:2502.08304v1`).

## Main declarations

* **Complete graphs $K_n$ (Lemma 2.1, Corollary 3.2)**:
  `Papers.arxiv_2502_08304.roots_charpoly_completeGraph`,
  `Papers.arxiv_2502_08304.adjEigenvalues_completeGraph_zero`,
  `Papers.arxiv_2502_08304.adjEigenvalues_completeGraph_of_pos`,
  `Papers.arxiv_2502_08304.esMatrix_completeGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeGraph`,
  `Papers.arxiv_2502_08304.roots_charpoly_esMatrix_completeGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeGraph_zero`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeGraph_of_pos`.
* **Regular graphs (Theorem 3.1)**:
  `Papers.arxiv_2502_08304.esEigenvalues_of_isRegularOfDegree`.
* **Complete bipartite graphs $K_{m,n}$ (Lemma 2.2, Theorem 3.4)**:
  `Papers.arxiv_2502_08304.roots_charpoly_completeBipartiteGraph`,
  `Papers.arxiv_2502_08304.adjEigenvalues_completeBipartiteGraph_zero`,
  `Papers.arxiv_2502_08304.adjEigenvalues_completeBipartiteGraph_middle`,
  `Papers.arxiv_2502_08304.adjEigenvalues_completeBipartiteGraph_last`,
  `Papers.arxiv_2502_08304.esMatrix_completeBipartiteGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeBipartiteGraph`,
  `Papers.arxiv_2502_08304.roots_charpoly_esMatrix_completeBipartiteGraph`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeBipartiteGraph_zero`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeBipartiteGraph_middle`,
  `Papers.arxiv_2502_08304.esEigenvalues_completeBipartiteGraph_last`.

## Source correspondence

* `main.tex`, Section 2 (lines 100–106, Lemmas 2.1–2.2) and
  Section 3 (lines 117–150, Theorem 3.1, Corollary 3.2, and Theorem 3.4).
* In Lemma 2.2 (`main.tex` line 105), the zero eigenvalue range is printed as
  $\lambda_2 = \lambda_3 = \dots = \lambda_{m+n-2} = 0$, omitting $\lambda_{m+n-1} = 0$; this
  index slip is corrected in the proof of Theorem 3.4 (`main.tex` line 148) and in the formal
  statements below.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private spectral and isomorphism helpers -/

private lemma ofFn_eq_of_antitone_of_map_eq {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f)
    {l : List ℝ} (hl : l.Pairwise (· ≥ ·))
    (hm : Multiset.map f Finset.univ.val = (l : Multiset ℝ)) :
    List.ofFn f = l := by
  have hperm : List.Perm (List.ofFn f) l := by
    rw [← Multiset.coe_eq_coe, ← hm]
    simp [List.ofFn_eq_map, Fin.univ_val_map]
  have hsort : (List.ofFn f).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hf (le_of_lt hij)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) hsort hl

private lemma pairwise_replicate_ge (k : ℕ) (a : ℝ) : (List.replicate k a).Pairwise (· ≥ ·) :=
  List.pairwise_replicate.mpr (Or.inr le_rfl)

private lemma multiset_map_fin_cast {m n : ℕ} (h : m = n) (g : Fin m → ℝ) :
    Multiset.map (fun i : Fin n ↦ g (Fin.cast h.symm i)) Finset.univ.val =
      Multiset.map g Finset.univ.val := by
  change Multiset.map (g ∘ Fin.cast h.symm) Finset.univ.val = Multiset.map g Finset.univ.val
  rw [← Multiset.map_map g (Fin.cast h.symm)]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv (finCongr h.symm))

private def completeBipartiteFinIso (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g completeMultipartiteGraphFin ![m, n] where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | .inl a => ⟨0, a⟩
        | .inr b => ⟨1, b⟩
      invFun := fun u ↦ match u with
        | ⟨⟨0, _⟩, a⟩ => .inl a
        | ⟨⟨1, _⟩, b⟩ => .inr b
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun u ↦ by rcases u with ⟨⟨i, _⟩, x⟩; interval_cases i <;> rfl }
  map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp

private lemma degree_completeBipartiteGraph_inl (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (u : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl u) = n := by
  rw [← card_neighborFinset_eq_degree]
  have hmem : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v; rcases v with a | b <;> simp
  rw [hmem, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma degree_completeBipartiteGraph_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (v : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr v) = m := by
  rw [← card_neighborFinset_eq_degree]
  have hmem : (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr v) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext u; rcases u with a | b <;> simp
  rw [hmem, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma roots_charpoly_esMatrix_eq_map_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℝ}
    (hc : ∀ i : Fin (Fintype.card V), esEigenvalues G i = c * G.adjEigenvalues i) :
    (esMatrix G).charpoly.roots =
      Multiset.map (fun x ↦ c * x) (G.adjMatrix ℝ).charpoly.roots := by
  rw [roots_charpoly_esMatrix, G.roots_charpoly_adjMatrix_real, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ hc i

/-! ### Complete graphs $K_n$ and regular graphs (Section 2, Section 3) -/

/-- The multiset of real adjacency eigenvalues of the complete graph $K_n$ ($n \ge 1$) consists of
$n - 1$ with multiplicity $1$ and $-1$ with multiplicity $n - 1$. -/
theorem roots_charpoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ).charpoly.roots =
      {((n : ℝ) - 1)} + Multiset.replicate (n - 1) (-1) := by
  have h := SimpleGraph.roots_charpoly_weightedAdjMatrix_top (n := n) hn adjWeight
  rw [weightedAdjMatrix_adjWeight_eq_adjMatrix] at h
  rw [h]
  simp only [adjWeight_def, mul_one, Nat.cast_sub hn, Nat.cast_one]

private lemma list_ofFn_adjEigenvalues_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    List.ofFn (fun i : Fin n ↦
        (⊤ : SimpleGraph (Fin n)).adjEigenvalues (Fin.cast (Fintype.card_fin n).symm i)) =
      ((n : ℝ) - 1) :: List.replicate (n - 1) (-1) := by
  let G := (⊤ : SimpleGraph (Fin n))
  let f : Fin n → ℝ := fun i ↦ G.adjEigenvalues (Fin.cast (Fintype.card_fin n).symm i)
  have hf : Antitone f := fun _ _ hij ↦ G.adjEigenvalues_antitone hij
  have hm : Multiset.map f Finset.univ.val =
      ((((n : ℝ) - 1) :: List.replicate (n - 1) (-1) : List ℝ) : Multiset ℝ) := by
    dsimp only [f]
    rw [multiset_map_fin_cast (Fintype.card_fin n), ← G.roots_charpoly_adjMatrix_real,
      roots_charpoly_completeGraph hn, Multiset.singleton_add, ← Multiset.coe_replicate,
      Multiset.cons_coe]
  have hpair : ((((n : ℝ) - 1) :: List.replicate (n - 1) (-1) : List ℝ)).Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, pairwise_replicate_ge (n - 1) (-1)⟩
    rw [(List.mem_replicate.mp hx).2]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact ofFn_eq_of_antitone_of_map_eq hf hpair hm

/-- The largest adjacency eigenvalue of $K_n$ ($n \ge 1$) equals $n - 1$. -/
theorem adjEigenvalues_completeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).adjEigenvalues ⟨0, by simp; omega⟩ = (n : ℝ) - 1 := by
  have hget := congrArg (fun l : List ℝ ↦ l[0]?) (list_ofFn_adjEigenvalues_completeGraph hn)
  simp only [List.getElem?_ofFn, show 0 < n by omega, ↓reduceDIte, List.getElem?_cons_zero,
    Option.some.injEq] at hget
  exact hget

/-- Every adjacency eigenvalue of $K_n$ beyond index $0$ equals $-1$. -/
theorem adjEigenvalues_completeGraph_of_pos {n : ℕ} {i : Fin (Fintype.card (Fin n))}
    (hi : 0 < i.1) :
    (⊤ : SimpleGraph (Fin n)).adjEigenvalues i = -1 := by
  have hn : 1 ≤ n := by
    have hlt := i.isLt
    simp only [Fintype.card_fin] at hlt
    omega
  have hlist := list_ofFn_adjEigenvalues_completeGraph hn
  let j : Fin n := Fin.cast (Fintype.card_fin n) i
  have hj1 : j.1 = (j.1 - 1) + 1 := by
    have : 0 < j.1 := by simpa [j] using hi
    omega
  have hj_sub : j.1 - 1 < n - 1 := by omega
  have hget := congrArg (fun l : List ℝ ↦ l[j.1]?) hlist
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta] at hget
  rw [hj1, List.getElem?_cons_succ, List.getElem?_replicate] at hget
  simp only [hj_sub, ↓reduceIte, Option.some.injEq] at hget
  simpa [j] using hget

/-- For any $r$-regular finite simple graph $G$, its Euler-Sombor eigenvalues satisfy
$\nu_i(G) = r \sqrt{3} \, \lambda_i(G)$. -/
theorem esEigenvalues_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) :
    esEigenvalues G i = (r : ℝ) * Real.sqrt 3 * G.adjEigenvalues i :=
  esEigenvalues_eq_mul_adjEigenvalues_of_esMatrix_eq_smul
    (by positivity) (esMatrix_of_isRegularOfDegree hreg) i

/-- The Euler-Sombor matrix of $K_n$ equals $((n - 1)\sqrt{3}) A(K_n)$. -/
theorem esMatrix_completeGraph (n : ℕ) :
    esMatrix (⊤ : SimpleGraph (Fin n)) =
      (((n - 1 : ℕ) : ℝ) * Real.sqrt 3) • (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa only [Fintype.card_fin] using IsRegularOfDegree.top (V := Fin n)
  exact esMatrix_of_isRegularOfDegree hreg

/-- Each Euler-Sombor eigenvalue of $K_n$ equals $(n - 1)\sqrt{3}$ times the corresponding
adjacency eigenvalue. -/
theorem esEigenvalues_completeGraph {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    esEigenvalues (⊤ : SimpleGraph (Fin n)) i =
      ((n - 1 : ℕ) : ℝ) * Real.sqrt 3 * (⊤ : SimpleGraph (Fin n)).adjEigenvalues i :=
  esEigenvalues_eq_mul_adjEigenvalues_of_esMatrix_eq_smul
    (by positivity) (esMatrix_completeGraph n) i

/-- The multiset of Euler-Sombor eigenvalues of $K_n$ ($n \ge 1$) consists of
$(n - 1)^2 \sqrt{3}$ with multiplicity $1$ and $-(n - 1)\sqrt{3}$ with multiplicity $n - 1$. -/
theorem roots_charpoly_esMatrix_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (esMatrix (⊤ : SimpleGraph (Fin n))).charpoly.roots =
      {((n : ℝ) - 1) ^ 2 * Real.sqrt 3} +
        Multiset.replicate (n - 1) (-(((n : ℝ) - 1) * Real.sqrt 3)) := by
  rw [esMatrix_def,
    SimpleGraph.roots_charpoly_weightedAdjMatrix_top (n := n) hn eulerSomborWeight,
    eulerSomborWeight_self (Nat.cast_nonneg _), Nat.cast_sub hn, Nat.cast_one]
  have h1 : ((n : ℝ) - 1) * (Real.sqrt 3 * ((n : ℝ) - 1)) =
      ((n : ℝ) - 1) ^ 2 * Real.sqrt 3 := by ring
  have h2 : -(Real.sqrt 3 * ((n : ℝ) - 1)) = -(((n : ℝ) - 1) * Real.sqrt 3) := by ring
  rw [h1, h2]

/-- The largest Euler-Sombor eigenvalue of $K_n$ ($n \ge 1$) equals $(n - 1)^2 \sqrt{3}$. -/
theorem esEigenvalues_completeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    esEigenvalues (⊤ : SimpleGraph (Fin n)) ⟨0, by simp; omega⟩ =
      ((n : ℝ) - 1) ^ 2 * Real.sqrt 3 := by
  rw [esEigenvalues_completeGraph, adjEigenvalues_completeGraph_zero hn, Nat.cast_sub hn,
    Nat.cast_one]
  ring

/-- Every Euler-Sombor eigenvalue of $K_n$ beyond index $0$ equals $-(n - 1)\sqrt{3}$. -/
theorem esEigenvalues_completeGraph_of_pos {n : ℕ} {i : Fin (Fintype.card (Fin n))}
    (hi : 0 < i.1) :
    esEigenvalues (⊤ : SimpleGraph (Fin n)) i =
      -(((n : ℝ) - 1) * Real.sqrt 3) := by
  have hn : 1 ≤ n := by
    have hlt := i.isLt
    simp only [Fintype.card_fin] at hlt
    omega
  rw [esEigenvalues_completeGraph, adjEigenvalues_completeGraph_of_pos hi, Nat.cast_sub hn,
    Nat.cast_one]
  ring

/-! ### Complete bipartite graphs $K_{m,n}$ (Section 2, Section 3) -/

/-- The multiset of real adjacency eigenvalues of the complete bipartite graph $K_{m,n}$
($m, n \ge 1$) consists of $\sqrt{m n}$, $0$ with multiplicity $m + n - 2$, and $-\sqrt{m n}$. -/
theorem roots_charpoly_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ).charpoly.roots =
      {Real.sqrt ((m : ℝ) * (n : ℝ))} + Multiset.replicate (m + n - 2) 0 +
        {-Real.sqrt ((m : ℝ) * (n : ℝ))} := by
  classical
  let e := completeBipartiteFinIso m n
  have hchar : ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ).charpoly =
      ((completeMultipartiteGraphFin ![m, n]).adjMatrix ℝ).charpoly :=
    e.charpoly_adjMatrix_eq ℝ
  rw [hchar, ← weightedAdjMatrix_adjWeight_eq_adjMatrix,
    charpoly_weightedAdjMatrix_completeBipartiteFin hm hn adjWeight adjWeight_comm,
    adjWeight_def, mul_one]
  let r := Real.sqrt ((m : ℝ) * (n : ℝ))
  have h1 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have h2 : Polynomial.X + Polynomial.C r ≠ 0 := (Polynomial.monic_X_add_C r).ne_zero
  have h3 : (Polynomial.X : Polynomial ℝ) ^ (m + n - 2) ≠ 0 :=
    (Polynomial.monic_X_pow (m + n - 2)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C,
    show Polynomial.X + Polynomial.C r = Polynomial.X - Polynomial.C (-r) by
      rw [map_neg, sub_neg_eq_add],
    Polynomial.roots_X_sub_C, Polynomial.roots_X_pow, Multiset.nsmul_singleton,
    add_assoc, add_comm {-r} _, ← add_assoc]

private lemma list_ofFn_adjEigenvalues_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (hcard : Fintype.card (Fin m ⊕ Fin n) = m + n) :
    List.ofFn (fun j : Fin (m + n) ↦
        (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues (Fin.cast hcard.symm j)) =
      Real.sqrt ((m : ℝ) * (n : ℝ)) ::
        (List.replicate (m + n - 2) 0 ++ [-Real.sqrt ((m : ℝ) * (n : ℝ))]) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let f : Fin (m + n) → ℝ := fun j ↦ G.adjEigenvalues (Fin.cast hcard.symm j)
  have hf : Antitone f := fun _ _ hij ↦ G.adjEigenvalues_antitone hij
  let r := Real.sqrt ((m : ℝ) * (n : ℝ))
  let l : List ℝ := r :: (List.replicate (m + n - 2) 0 ++ [-r])
  have hm_map : Multiset.map f Finset.univ.val = (l : Multiset ℝ) := by
    dsimp only [f]
    rw [multiset_map_fin_cast hcard G.adjEigenvalues, ← G.roots_charpoly_adjMatrix_real,
      roots_charpoly_completeBipartiteGraph hm hn]
    dsimp only [l, r]
    rw [add_assoc, Multiset.singleton_add, ← Multiset.coe_replicate,
      show ({-Real.sqrt ((m : ℝ) * (n : ℝ))} : Multiset ℝ) =
        ↑[-Real.sqrt ((m : ℝ) * (n : ℝ))] from rfl,
      Multiset.coe_add, Multiset.cons_coe]
  have hpair : l.Pairwise (· ≥ ·) := by
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have htail : (List.replicate (m + n - 2) 0 ++ [-r]).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨pairwise_replicate_ge (m + n - 2) 0, by simp, fun x hx y hy ↦ ?_⟩
      rw [(List.mem_replicate.mp hx).2]
      simp only [List.mem_singleton] at hy
      linarith
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, htail⟩
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact (List.mem_replicate.mp hy).2 ▸ hr0
    · simp only [List.mem_singleton] at hy; linarith
  exact ofFn_eq_of_antitone_of_map_eq hf hpair hm_map

/-- The largest adjacency eigenvalue of $K_{m,n}$ ($m, n \ge 1$) equals $\sqrt{m n}$. -/
theorem adjEigenvalues_completeBipartiteGraph_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues ⟨0, by simp; omega⟩ =
      Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  have hget := congrArg (fun lst : List ℝ ↦ lst[0]?)
    (list_ofFn_adjEigenvalues_completeBipartiteGraph hm hn hcard)
  simp only [List.getElem?_ofFn, show 0 < m + n by omega, ↓reduceDIte, List.getElem?_cons_zero,
    Option.some.injEq] at hget
  exact hget

/-- The interior adjacency eigenvalues of $K_{m,n}$ ($m, n \ge 1$) vanish. -/
theorem adjEigenvalues_completeBipartiteGraph_middle {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) (hi1 : 0 < i.1) (hi2 : i.1 + 1 < m + n) :
    (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues i = 0 := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  have hlist := list_ofFn_adjEigenvalues_completeBipartiteGraph hm hn hcard
  let j : Fin (m + n) := Fin.cast hcard i
  have hj1 : j.1 = (j.1 - 1) + 1 := by
    have : 0 < j.1 := by simpa [j] using hi1
    omega
  have hj_sub : j.1 - 1 < (List.replicate (m + n - 2) (0 : ℝ)).length := by
    rw [List.length_replicate]
    have : j.1 + 1 < m + n := by simpa [j] using hi2
    omega
  have hget := congrArg (fun lst : List ℝ ↦ lst[j.1]?) hlist
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta] at hget
  rw [hj1, List.getElem?_cons_succ, List.getElem?_append_left hj_sub, List.getElem?_replicate]
    at hget
  rw [List.length_replicate] at hj_sub
  simp only [hj_sub, ↓reduceIte, Option.some.injEq] at hget
  simpa [j] using hget

/-- The smallest adjacency eigenvalue of $K_{m,n}$ ($m, n \ge 1$) equals $-\sqrt{m n}$. -/
theorem adjEigenvalues_completeBipartiteGraph_last {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues ⟨m + n - 1, by simp; omega⟩ =
      -Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  have hlist := list_ofFn_adjEigenvalues_completeBipartiteGraph hm hn hcard
  let j : Fin (m + n) := ⟨m + n - 1, by omega⟩
  have h1 : j.1 = (m + n - 2) + 1 := by dsimp [j]; omega
  have hget := congrArg (fun lst : List ℝ ↦ lst[j.1]?) hlist
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Fin.eta] at hget
  rw [h1, List.getElem?_cons_succ, List.getElem?_append_right (by simp)] at hget
  simp only [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at hget
  exact hget

/-- The Euler-Sombor matrix of $K_{m,n}$ equals $\sqrt{m^2 + n^2 + m n} \, A(K_{m,n})$. -/
theorem esMatrix_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    esMatrix (completeBipartiteGraph (Fin m) (Fin n)) =
      Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) •
        (completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ := by
  refine esMatrix_eq_smul_adjMatrix_of_const fun u v huv ↦ ?_
  rcases u with a | b <;> rcases v with a' | b'
  · simp at huv
  · rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr,
      eulerSomborWeight_def]
    congr 1; ring
  · rw [degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl,
      eulerSomborWeight_def]
  · simp at huv

/-- Every Euler-Sombor eigenvalue of $K_{m,n}$ equals $\sqrt{m^2 + n^2 + m n}$ times the
corresponding adjacency eigenvalue. -/
theorem esEigenvalues_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) :
    esEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) i =
      Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) *
        (completeBipartiteGraph (Fin m) (Fin n)).adjEigenvalues i :=
  esEigenvalues_eq_mul_adjEigenvalues_of_esMatrix_eq_smul
    (Real.sqrt_nonneg _) (esMatrix_completeBipartiteGraph m n) i

/-- The multiset of Euler-Sombor eigenvalues of $K_{m,n}$ ($m, n \ge 1$) consists of
$\sqrt{m^2 + n^2 + m n}\sqrt{m n}$, $0$ with multiplicity $m + n - 2$, and
$-\sqrt{m^2 + n^2 + m n}\sqrt{m n}$. -/
theorem roots_charpoly_esMatrix_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    (esMatrix (completeBipartiteGraph (Fin m) (Fin n))).charpoly.roots =
      {Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) *
          Real.sqrt ((m : ℝ) * (n : ℝ))} +
        Multiset.replicate (m + n - 2) 0 +
        {-(Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) *
          Real.sqrt ((m : ℝ) * (n : ℝ)))} := by
  rw [roots_charpoly_esMatrix_eq_map_mul (esEigenvalues_completeBipartiteGraph m n),
    roots_charpoly_completeBipartiteGraph hm hn]
  simp [Multiset.map_replicate, mul_neg]

/-- The largest Euler-Sombor eigenvalue of $K_{m,n}$ ($m, n \ge 1$) equals
$\sqrt{m^2 + n^2 + m n}\sqrt{m n}$. -/
theorem esEigenvalues_completeBipartiteGraph_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    esEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) ⟨0, by simp; omega⟩ =
      Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) *
        Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  rw [esEigenvalues_completeBipartiteGraph, adjEigenvalues_completeBipartiteGraph_zero hm hn]

/-- The interior Euler-Sombor eigenvalues of $K_{m,n}$ ($m, n \ge 1$) vanish. -/
theorem esEigenvalues_completeBipartiteGraph_middle {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    (i : Fin (Fintype.card (Fin m ⊕ Fin n))) (hi1 : 0 < i.1) (hi2 : i.1 + 1 < m + n) :
    esEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) i = 0 := by
  rw [esEigenvalues_completeBipartiteGraph,
    adjEigenvalues_completeBipartiteGraph_middle hm hn i hi1 hi2, mul_zero]

/-- The smallest Euler-Sombor eigenvalue of $K_{m,n}$ ($m, n \ge 1$) equals
$-\sqrt{m^2 + n^2 + m n}\sqrt{m n}$. -/
theorem esEigenvalues_completeBipartiteGraph_last {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] :
    esEigenvalues (completeBipartiteGraph (Fin m) (Fin n)) ⟨m + n - 1, by simp; omega⟩ =
      -(Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ)) *
        Real.sqrt ((m : ℝ) * (n : ℝ))) := by
  rw [esEigenvalues_completeBipartiteGraph, adjEigenvalues_completeBipartiteGraph_last hm hn,
    mul_neg]

end Papers.arxiv_2502_08304

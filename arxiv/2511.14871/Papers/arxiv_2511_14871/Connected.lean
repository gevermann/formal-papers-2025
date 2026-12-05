module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
   "On Fair and Tolerant Colorings of Graphs", arXiv:2511.14871,
   https://arxiv.org/abs/2511.14871 (2025-11-21). Original paper copyright (c) 2025
   Saeed Shaebani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2511_14871.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Fair and Tolerant Colorings of Connected Graphs

This module formalizes Subsection 2.2 (*The Case of Connected Graphs*, `lines 561–784`) of Saeed
Shaebani, *On Fair and Tolerant Colorings of Graphs* (`arXiv:2511.14871`,
`FAT_3rd_Edition_Arxiv.tex`), resolving Questions 1–5 within the
class of finite nonempty connected simple graphs:

1. **Crown bipartite graphs (`crownBipartiteGraph n = SimpleGraph.crownGraph n`)**: the graph
   $G_1 = K_{n,n} - M$ on `Fin 2 × Fin n` obtained by deleting a perfect matching from $K_{n,n}$.
   For $n \ge 3$, $G_1$ is connected, $(n - 1)$-regular, and satisfies $\chi(G_1) = 2$ and
   $\chi^{\mathrm{FAT}}(G_1) = n$.
2. **Cliques with pendant triangles (`cliquePendantTrianglesGraph n`)**: the graph $G_2$ on
   `Fin n ⊕ (Fin n × (Σ _ : Fin ((n - 1) / 2), Fin 2))` obtained as the corona of $K_n$ with
   $\frac{n - 1}{2}$ disjoint edges ($K_2$). For odd $n \ge 5$, $G_2$ is connected with minimum
   degree $2$, $\chi(G_2) = n$, and $\chi^{\mathrm{FAT}}(G_2) = 2$.
3. **Divergence and unbounded gaps on connected graphs**: Theorem 2.3 and
   Remark 4 (`\label{Q1}`–`\label{Q5}` for connected graphs).
-/

public section

namespace Papers.arxiv_2511_14871

open Function SimpleGraph
open scoped Finset

/-! ### 1. Crown Bipartite Graphs ($G_1 = K_{n,n} - M$) -/

section CrownBipartiteGraph

/-- For `3 ≤ n`, the crown bipartite graph `crownBipartiteGraph n` is connected. -/
theorem connected_crownBipartiteGraph {n : ℕ} (hn : 3 ≤ n) :
    (crownBipartiteGraph n).Connected := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hadj01 : ∀ {i j : Fin n}, i ≠ j →
      (crownBipartiteGraph n).Reachable (0, i) (1, j) :=
    fun hij ↦ (SimpleGraph.crownGraph_adj.mpr ⟨(by decide : (0 : Fin 2) ≠ 1), hij⟩).reachable
  have hadj10 : ∀ {i j : Fin n}, i ≠ j →
      (crownBipartiteGraph n).Reachable (1, i) (0, j) :=
    fun hij ↦ (SimpleGraph.crownGraph_adj.mpr ⟨(by decide : (1 : Fin 2) ≠ 0), hij⟩).reachable
  have hbase : ∀ u : Fin 2 × Fin n, (crownBipartiteGraph n).Reachable (0, i₀) u := by
    rintro ⟨a, j⟩
    fin_cases a
    · by_cases hj0 : j = i₀
      · subst hj0; exact Reachable.refl _
      · by_cases hj1 : j = i₁
        · subst hj1
          exact (hadj01 h02).trans (hadj10 h12.symm)
        · exact (hadj01 h01).trans (hadj10 (Ne.symm hj1))
    · by_cases hj0 : j = i₀
      · subst hj0
        exact ((hadj01 h01).trans (hadj10 h12)).trans (hadj01 h02.symm)
      · exact hadj01 (Ne.symm hj0)
  have : Nonempty (Fin 2 × Fin n) := ⟨(0, i₀)⟩
  exact ⟨fun u v ↦ (hbase u).symm.trans (hbase v)⟩

/-- Every vertex of `crownBipartiteGraph n` has degree `n - 1`. -/
theorem degree_crownBipartiteGraph (n : ℕ) (u : Fin 2 × Fin n) :
    (crownBipartiteGraph n).degree u = n - 1 :=
  SimpleGraph.degree_crownGraph n u

/-- The crown bipartite graph `crownBipartiteGraph n` is `(n - 1)`-regular. -/
theorem isRegularOfDegree_crownBipartiteGraph (n : ℕ) :
    (crownBipartiteGraph n).IsRegularOfDegree (n - 1) :=
  SimpleGraph.isRegularOfDegree_crownGraph n

/-- For `1 ≤ n`, `crownBipartiteGraph n` has minimum degree `n - 1`. -/
theorem minDegree_crownBipartiteGraph {n : ℕ} (hn : 1 ≤ n) :
    (crownBipartiteGraph n).minDegree = n - 1 := by
  have : Nonempty (Fin 2 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  exact (isRegularOfDegree_crownBipartiteGraph n).minDegree_eq

/-- For `2 ≤ n`, the crown bipartite graph `crownBipartiteGraph n` has chromatic number `2`. -/
theorem chromaticNumber_crownBipartiteGraph {n : ℕ} (hn : 2 ≤ n) :
    (crownBipartiteGraph n).chromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hcol : (crownBipartiteGraph n).Colorable 2 :=
      ⟨Coloring.mk Prod.fst fun hadj ↦ (SimpleGraph.crownGraph_adj.mp hadj).1⟩
    exact hcol.chromaticNumber_le
  · refine two_le_chromaticNumber_of_adj
      (u := (0, ⟨0, by omega⟩)) (v := (1, ⟨1, by omega⟩)) ?_
    rw [crownBipartiteGraph_def, SimpleGraph.crownGraph_adj]
    simp [Fin.ext_iff]

/-- For `3 ≤ n`, the crown bipartite graph `crownBipartiteGraph n` has FAT chromatic number `n`. -/
theorem fatChromaticNumber_crownBipartiteGraph {n : ℕ} (hn : 3 ≤ n) :
    (crownBipartiteGraph n).fatChromaticNumber = n := by
  classical
  refine le_antisymm ?_ ?_
  · have hle := fatChromaticNumber_le_minDegree_add_one_of_connected
      (connected_crownBipartiteGraph hn)
    rw [minDegree_crownBipartiteGraph (by omega)] at hle
    omega
  · let c : Fin 2 × Fin n → Fin n := Prod.snd
    have hsurj : Surjective c := fun i ↦ ⟨(0, i), rfl⟩
    have hn_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - 1 by omega)
    have hα_mem : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
      exact_mod_cast (show 1 ≤ n - 1 by omega)
    have hinter : ∀ (u : Fin 2 × Fin n) (r : Fin n),
        (crownBipartiteGraph n).neighborInterCard u (c ⁻¹' {r}) =
          if c u = r then 0 else 1 := by
      intro u r
      rw [neighborInterCard_eq_card_filter, SimpleGraph.neighborFinset_crownGraph]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c]
      have hflt : (({u.1} : Finset (Fin 2))ᶜ ×ˢ ({u.2} : Finset (Fin n))ᶜ).filter
          (fun w : Fin 2 × Fin n ↦ w.2 = r) =
          ({u.1} : Finset (Fin 2))ᶜ ×ˢ (({u.2} : Finset (Fin n))ᶜ.filter (· = r)) := by
        ext ⟨a, b⟩
        simp [and_left_comm, and_assoc]
      rw [hflt, Finset.card_product]
      have hcard1 : #({u.1} : Finset (Fin 2))ᶜ = 1 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      rw [hcard1, one_mul]
      split_ifs with hur
      · subst hur
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hxu
        exact (Finset.mem_compl.mp hx) (Finset.mem_singleton.mpr hxu)
      · have hflt2 : ({u.2} : Finset (Fin n))ᶜ.filter (· = r) = {r} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hxu ↦ hur (hxu.symm.trans h), h⟩⟩
        rw [hflt2, Finset.card_singleton]
    have hc : (crownBipartiteGraph n).IsFairTolerantColoringWith c
        (1 / ((n - 1 : ℕ) : ℝ)) 0 :=
      IsFairTolerantColoringWith.of_degree hsurj hα_mem ⟨le_rfl, zero_le_one⟩
        (fun u r hne ↦ by
          simp only [hinter u r, hne, ↓reduceIte, degree_crownBipartiteGraph, Nat.cast_one,
            one_div_mul_cancel hn_pos.ne'])
        (fun u ↦ by simp [hinter u (c u)])
    exact IsFairTolerantColorable.le_fatChromaticNumber ⟨c, 1 / ((n - 1 : ℕ) : ℝ), 0, hc⟩

end CrownBipartiteGraph

/-! ### 2. Cliques with Pendant Triangles ($G_2$) -/

section CliquePendantTrianglesGraph

private abbrev PendantTriangleFiber (n : ℕ) :=
  SimpleGraph.sigmaGraph fun _ : Fin ((n - 1) / 2) ↦ (⊤ : SimpleGraph (Fin 2))

private abbrev CliquePendantVert (n : ℕ) :=
  Fin n ⊕ (Fin n × (Σ _ : Fin ((n - 1) / 2), Fin 2))

private lemma neighborSet_pendantTriangleFiber (n : ℕ)
    (q : Σ _ : Fin ((n - 1) / 2), Fin 2) :
    (PendantTriangleFiber n).neighborSet q = {⟨q.1, 1 - q.2⟩} := by
  rcases q with ⟨j, b⟩
  ext ⟨j', b'⟩
  simp only [mem_neighborSet, PendantTriangleFiber, SimpleGraph.sigmaGraph_adj_mk,
    top_adj, Set.mem_singleton_iff, Sigma.mk.inj_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, hb⟩
    dsimp only at hb
    refine ⟨rfl, heq_of_eq ?_⟩
    fin_cases b <;> fin_cases b' <;> simp at hb ⊢
  · rintro ⟨rfl, hb⟩
    have hb' : b' = 1 - b := eq_of_heq hb
    subst hb'
    refine ⟨rfl, ?_⟩
    dsimp only
    fin_cases b <;> decide

private lemma ncard_neighborSet_cliquePendantTrianglesGraph_inl {n : ℕ} (hn_odd : Odd n)
    (i : Fin n) :
    ((cliquePendantTrianglesGraph n).neighborSet (Sum.inl i)).ncard = 2 * (n - 1) := by
  rw [cliquePendantTrianglesGraph_def, SimpleGraph.neighborSet_corona_inl]
  have hdisj : Disjoint (Sum.inl '' (⊤ : SimpleGraph (Fin n)).neighborSet i)
      (Sum.inr '' (({i} : Set (Fin n)) ×ˢ
        (Set.univ : Set (Σ _ : Fin ((n - 1) / 2), Fin 2)))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    cases h
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_univ,
    Nat.card_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.card_fin]
  have htop : ((⊤ : SimpleGraph (Fin n)).neighborSet i).ncard = n - 1 := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset i = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [htop]
  obtain ⟨k, rfl⟩ := hn_odd
  omega

private lemma ncard_neighborSet_cliquePendantTrianglesGraph_inr (n : ℕ)
    (p : Fin n × (Σ _ : Fin ((n - 1) / 2), Fin 2)) :
    ((cliquePendantTrianglesGraph n).neighborSet (Sum.inr p)).ncard = 2 := by
  rw [cliquePendantTrianglesGraph_def, SimpleGraph.neighborSet_corona_inr]
  have hnotmem : Sum.inl p.1 ∉ Sum.inr '' (({p.1} : Set (Fin n)) ×ˢ
      (PendantTriangleFiber n).neighborSet p.2) := by
    rintro ⟨_, _, h⟩; cases h
  rw [Set.ncard_insert_of_notMem hnotmem, Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_prod, Set.ncard_singleton, one_mul, neighborSet_pendantTriangleFiber,
    Set.ncard_singleton]

/-- For `1 ≤ n`, `cliquePendantTrianglesGraph n` is connected. -/
theorem connected_cliquePendantTrianglesGraph {n : ℕ} (hn : 1 ≤ n) :
    (cliquePendantTrianglesGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [cliquePendantTrianglesGraph_def]
  exact connected_top.corona _

/-- For odd `n`, every core vertex `Sum.inl i` of `cliquePendantTrianglesGraph n` has degree
`2 * (n - 1)`. -/
theorem degree_cliquePendantTrianglesGraph_core {n : ℕ} (hn_odd : Odd n)
    [DecidableRel (cliquePendantTrianglesGraph n).Adj] (i : Fin n) :
    (cliquePendantTrianglesGraph n).degree (Sum.inl i) = 2 * (n - 1) := by
  rw [← ncard_neighborSet, ncard_neighborSet_cliquePendantTrianglesGraph_inl hn_odd i]

/-- Every pendant-triangle leaf vertex `Sum.inr p` of `cliquePendantTrianglesGraph n` has degree
`2`. -/
theorem degree_cliquePendantTrianglesGraph_leaf (n : ℕ)
    [DecidableRel (cliquePendantTrianglesGraph n).Adj]
    (p : Fin n × (Σ _ : Fin ((n - 1) / 2), Fin 2)) :
    (cliquePendantTrianglesGraph n).degree (Sum.inr p) = 2 := by
  rw [← ncard_neighborSet, ncard_neighborSet_cliquePendantTrianglesGraph_inr n p]

/-- For odd `n ≥ 3`, `cliquePendantTrianglesGraph n` has minimum degree `2`. -/
theorem minDegree_cliquePendantTrianglesGraph {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    [DecidableRel (cliquePendantTrianglesGraph n).Adj] :
    (cliquePendantTrianglesGraph n).minDegree = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := (cliquePendantTrianglesGraph n).minDegree_le_degree
      (Sum.inr (⟨0, by omega⟩, ⟨⟨0, by omega⟩, 0⟩))
    rwa [degree_cliquePendantTrianglesGraph_leaf] at hle
  · have : Nonempty (CliquePendantVert n) := ⟨Sum.inl ⟨0, by omega⟩⟩
    obtain ⟨v, hv⟩ := (cliquePendantTrianglesGraph n).exists_minimal_degree_vertex
    rw [hv]
    rcases v with i | p
    · rw [degree_cliquePendantTrianglesGraph_core hn_odd i]; omega
    · rw [degree_cliquePendantTrianglesGraph_leaf]

private lemma mod_eq_of_lt_two_mul (a n : ℕ) (ha : a < 2 * n) :
    a % n = if a < n then a else a - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc a % n = (a - n + n) % n := by congr 1; omega
      _ = (a - n) % n := Nat.add_mod_right _ _
      _ = a - n := Nat.mod_eq_of_lt (by omega)

/-- For `3 ≤ n`, `cliquePendantTrianglesGraph n` has chromatic number `n`. -/
theorem chromaticNumber_cliquePendantTrianglesGraph {n : ℕ} (hn : 3 ≤ n) :
    (cliquePendantTrianglesGraph n).chromaticNumber = n := by
  refine le_antisymm ?_ ?_
  · let c : CliquePendantVert n → Fin n := fun v ↦ match v with
      | Sum.inl i => i
      | Sum.inr (i, ⟨_, b⟩) => ⟨(i.val + b.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hc : (cliquePendantTrianglesGraph n).Colorable n := by
      refine ⟨Coloring.mk c ?_⟩
      rintro (i | ⟨i, ⟨j, b⟩⟩) (i' | ⟨i', ⟨j', b'⟩⟩) hadj
      · exact hadj
      · rw [cliquePendantTrianglesGraph_def, SimpleGraph.corona_adj_inl_inr] at hadj
        subst hadj
        intro heq
        let bf : Fin 2 := b'
        have hval : i.val = (i.val + bf.val + 1) % n := congrArg Fin.val heq
        have hi := i.isLt
        have hb := bf.isLt
        rw [mod_eq_of_lt_two_mul (i.val + bf.val + 1) n (by omega)] at hval
        split_ifs at hval <;> omega
      · rw [cliquePendantTrianglesGraph_def, SimpleGraph.corona_adj_inr_inl] at hadj
        subst hadj
        intro heq
        let bf : Fin 2 := b
        have hval : (i.val + bf.val + 1) % n = i.val := congrArg Fin.val heq
        have hi := i.isLt
        have hb := bf.isLt
        rw [mod_eq_of_lt_two_mul (i.val + bf.val + 1) n (by omega)] at hval
        split_ifs at hval <;> omega
      · rw [cliquePendantTrianglesGraph_def, SimpleGraph.corona_adj_inr_inr,
          SimpleGraph.sigmaGraph_adj_mk] at hadj
        rcases hadj with ⟨rfl, rfl, h2⟩
        dsimp only at h2
        let bf : Fin 2 := b
        let bf' : Fin 2 := b'
        have hne : bf.val ≠ bf'.val := Fin.val_ne_of_ne h2
        intro heq
        have hval : (i.val + bf.val + 1) % n = (i.val + bf'.val + 1) % n := congrArg Fin.val heq
        have hi := i.isLt
        have hb := bf.isLt
        have hb' := bf'.isLt
        rw [mod_eq_of_lt_two_mul (i.val + bf.val + 1) n (by omega),
          mod_eq_of_lt_two_mul (i.val + bf'.val + 1) n (by omega)] at hval
        split_ifs at hval <;> omega
    exact hc.chromaticNumber_le
  · calc (n : ℕ∞) = (⊤ : SimpleGraph (Fin n)).chromaticNumber := by simp
      _ ≤ (cliquePendantTrianglesGraph n).chromaticNumber := by
        rw [cliquePendantTrianglesGraph_def]
        exact chromaticNumber_mono_of_hom (SimpleGraph.Embedding.coronaInl _ _).toHom

/-- For odd `n ≥ 3`, `cliquePendantTrianglesGraph n` admits a FAT `2`-coloring with parameters
`α = 1 / 2` and `β = 1 / 2`, partitioning vertices into the `Sum.inl` clique and the
pendant-triangle leaves `Sum.inr`. -/
theorem isFairTolerantColorable_two_cliquePendantTrianglesGraph {n : ℕ} (hn_odd : Odd n)
    (hn : 3 ≤ n) :
    (cliquePendantTrianglesGraph n).IsFairTolerantColorable 2 := by
  let c : CliquePendantVert n → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hsurj : Surjective c :=
    Fin.forall_fin_two.mpr
      ⟨⟨Sum.inl ⟨0, by omega⟩, rfl⟩,
       ⟨Sum.inr (⟨0, by omega⟩, ⟨⟨0, by omega⟩, 0⟩), rfl⟩⟩
  have hpre0 : c ⁻¹' {(0 : Fin 2)} = Set.range Sum.inl := by
    ext (i | p) <;> simp [c]
  have hpre1 : c ⁻¹' {(1 : Fin 2)} = Set.range Sum.inr := by
    ext (i | p) <;> simp [c]
  have hinter_inl : ∀ (i : Fin n) (r : Fin 2),
      (cliquePendantTrianglesGraph n).neighborInterCard (Sum.inl i) (c ⁻¹' {r}) = n - 1 := by
    intro i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [neighborInterCard_def, hpre0, cliquePendantTrianglesGraph_def,
        SimpleGraph.neighborSet_corona_inl]
      have hcap : Set.range Sum.inl ∩
          (Sum.inl '' (⊤ : SimpleGraph (Fin n)).neighborSet i ∪
            Sum.inr '' (({i} : Set (Fin n)) ×ˢ
              (Set.univ : Set (Σ _ : Fin ((n - 1) / 2), Fin 2)))) =
          Sum.inl '' (⊤ : SimpleGraph (Fin n)).neighborSet i := by
        ext (i' | p') <;> simp
      rw [hcap, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet,
        ← card_neighborFinset_eq_degree]
      have hset : (⊤ : SimpleGraph (Fin n)).neighborFinset i = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    · rw [neighborInterCard_def, hpre1, cliquePendantTrianglesGraph_def,
        SimpleGraph.neighborSet_corona_inl]
      have hcap : Set.range Sum.inr ∩
          (Sum.inl '' (⊤ : SimpleGraph (Fin n)).neighborSet i ∪
            Sum.inr '' (({i} : Set (Fin n)) ×ˢ
              (Set.univ : Set (Σ _ : Fin ((n - 1) / 2), Fin 2)))) =
          Sum.inr '' (({i} : Set (Fin n)) ×ˢ
            (Set.univ : Set (Σ _ : Fin ((n - 1) / 2), Fin 2))) := by
        ext (i' | p') <;> simp
      rw [hcap, Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_prod, Set.ncard_singleton, one_mul, Set.ncard_univ,
        Nat.card_sigma, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.card_fin]
      obtain ⟨k, rfl⟩ := hn_odd
      omega
  have hinter_inr : ∀ (p : Fin n × (Σ _ : Fin ((n - 1) / 2), Fin 2)) (r : Fin 2),
      (cliquePendantTrianglesGraph n).neighborInterCard (Sum.inr p) (c ⁻¹' {r}) = 1 := by
    intro p
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [neighborInterCard_def, hpre0, cliquePendantTrianglesGraph_def,
        SimpleGraph.neighborSet_corona_inr]
      have hcap : Set.range Sum.inl ∩
          insert (Sum.inl p.1) (Sum.inr '' (({p.1} : Set (Fin n)) ×ˢ
            (PendantTriangleFiber n).neighborSet p.2)) = {Sum.inl p.1} := by
        ext (i' | p') <;> simp
      rw [hcap, Set.ncard_singleton]
    · rw [neighborInterCard_def, hpre1, cliquePendantTrianglesGraph_def,
        SimpleGraph.neighborSet_corona_inr]
      have hcap : Set.range Sum.inr ∩
          insert (Sum.inl p.1) (Sum.inr '' (({p.1} : Set (Fin n)) ×ˢ
            (PendantTriangleFiber n).neighborSet p.2)) =
          Sum.inr '' (({p.1} : Set (Fin n)) ×ˢ (PendantTriangleFiber n).neighborSet p.2) := by
        ext (i' | p') <;> simp
      rw [hcap, Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_prod, Set.ncard_singleton, one_mul, neighborSet_pendantTriangleFiber,
        Set.ncard_singleton]
  have heq_half : ∀ (v : CliquePendantVert n) (r : Fin 2),
      ((cliquePendantTrianglesGraph n).neighborInterCard v (c ⁻¹' {r}) : ℝ) =
        (1 / 2 : ℝ) * (((cliquePendantTrianglesGraph n).neighborSet v).ncard : ℝ) := by
    rintro (i | p) r
    · rw [hinter_inl i r, ncard_neighborSet_cliquePendantTrianglesGraph_inl hn_odd i]
      push_cast; linarith
    · rw [hinter_inr p r, ncard_neighborSet_cliquePendantTrianglesGraph_inr n p]
      norm_num
  refine ⟨c, 1 / 2, 1 / 2, ?_⟩
  rw [isFairTolerantColoringWith_iff]
  exact ⟨hsurj, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun v ↦ Set.toFinite _, fun v r _ ↦ heq_half v r, fun v ↦ heq_half v (c v)⟩

/-- For `5 ≤ n`, `cliquePendantTrianglesGraph n` does not admit a FAT `3`-coloring. -/
theorem not_isFairTolerantColorable_three_cliquePendantTrianglesGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ (cliquePendantTrianglesGraph n).IsFairTolerantColorable 3 := by
  rintro ⟨c, α, β, hc⟩
  have hG := connected_cliquePendantTrianglesGraph (n := n) (by omega)
  let u : CliquePendantVert n := Sum.inr (⟨0, by omega⟩, ⟨⟨0, by omega⟩, 0⟩)
  have hncard_u : ((cliquePendantTrianglesGraph n).neighborSet u).ncard = 2 :=
    ncard_neighborSet_cliquePendantTrianglesGraph_inr n _
  have hsum := sum_neighborInterCard_preimage (hc.neighborSet_finite u) c
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hncard_u] at hsum
  have hpos : ∀ r : Fin 3, c u ≠ r →
      1 ≤ (cliquePendantTrianglesGraph n).neighborInterCard u (c ⁻¹' {r}) :=
    fun r hne ↦ hc.pos_neighborInterCard_of_ne_of_connected hG hne
  let r₁ : Fin 3 := if c u = 0 then 1 else 0
  have hne₁ : c u ≠ r₁ := (by decide : ∀ x : Fin 3, x ≠ if x = 0 then 1 else 0) (c u)
  have hcases : c u = 0 ∨ c u = 1 ∨ c u = 2 :=
    (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (c u)
  have hinter₁ : (cliquePendantTrianglesGraph n).neighborInterCard u (c ⁻¹' {r₁}) = 1 := by
    rcases hcases with hcu | hcu | hcu
    · simp only [hcu, ↓reduceIte, r₁]
      have h1 := hpos 1 (by rw [hcu]; decide)
      have h2 := hpos 2 (by rw [hcu]; decide)
      omega
    · simp only [hcu, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, r₁]
      have h0 := hpos 0 (by rw [hcu]; decide)
      have h2 := hpos 2 (by rw [hcu]; decide)
      omega
    · simp only [hcu, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, r₁]
      have h0 := hpos 0 (by rw [hcu]; decide)
      have h1 := hpos 1 (by rw [hcu]; decide)
      omega
  have hα : α = 1 / 2 := by
    have heq := hc.neighborInterCard_of_ne u r₁ hne₁
    rw [hinter₁, hncard_u] at heq
    push_cast at heq
    linarith
  have hrel := hc.beta_add_sub_one_mul_alpha_eq_one (v := u) (by omega)
  rw [Nat.cast_ofNat, hα] at hrel
  have hchr := hc.chromaticNumber_le_card_of_beta_eq_zero (by linarith)
  rw [Fintype.card_fin, chromaticNumber_cliquePendantTrianglesGraph (by omega)] at hchr
  norm_cast at hchr
  omega

/-- For odd `n ≥ 5`, `cliquePendantTrianglesGraph n` has FAT chromatic number `2`. -/
theorem fatChromaticNumber_cliquePendantTrianglesGraph {n : ℕ} (hn_odd : Odd n) (hn : 5 ≤ n) :
    (cliquePendantTrianglesGraph n).fatChromaticNumber = 2 := by
  let _ : DecidableRel (cliquePendantTrianglesGraph n).Adj := Classical.decRel _
  have hcol2 := isFairTolerantColorable_two_cliquePendantTrianglesGraph hn_odd (by omega)
  have hge2 : 2 ≤ (cliquePendantTrianglesGraph n).fatChromaticNumber :=
    hcol2.le_fatChromaticNumber
  have hle3 : (cliquePendantTrianglesGraph n).fatChromaticNumber ≤ 3 := by
    have h := fatChromaticNumber_le_minDegree_add_one_of_connected
      (connected_cliquePendantTrianglesGraph (n := n) (by omega))
    rw [minDegree_cliquePendantTrianglesGraph hn_odd (by omega)] at h
    exact h
  by_contra hne2
  have heq3 : (cliquePendantTrianglesGraph n).fatChromaticNumber = 3 := by omega
  exact not_isFairTolerantColorable_three_cliquePendantTrianglesGraph hn
    (heq3 ▸ (cliquePendantTrianglesGraph n).isFairTolerantColorable_fatChromaticNumber)

end CliquePendantTrianglesGraph

/-! ### 3. Main Connected Existence Theorem and Resolutions of Questions 1–5 -/

section ConnectedMainResults

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hH : H.Connected) : G.Connected := by
  have hne : Nonempty V := ⟨φ.symm hH.nonempty.some⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hH (φ u) (φ v)
  rw [← φ.symm_apply_apply u, ← φ.symm_apply_apply v]
  exact ⟨p.map φ.symm.toHom⟩

/-- Theorem 2.3: for every odd integer `n ≥ 5`, there exist finite nonempty
connected simple graphs `G₁` and `G₂` satisfying `χ(G₁) = 2`, `χ^FAT(G₁) = n`, `χ(G₂) = n`,
and `χ^FAT(G₂) = 2`. -/
theorem exists_connected_chromaticNumber_two_and_fatChromaticNumber_two
    {n : ℕ} (hn_odd : Odd n) (hn : 5 ≤ n) :
    (∃ (V₁ : Type) (_ : Fintype V₁) (_ : Nonempty V₁) (G₁ : SimpleGraph V₁),
      G₁.Connected ∧ G₁.chromaticNumber = 2 ∧ G₁.fatChromaticNumber = n) ∧
    (∃ (V₂ : Type) (_ : Fintype V₂) (_ : Nonempty V₂) (G₂ : SimpleGraph V₂),
      G₂.Connected ∧ G₂.chromaticNumber = n ∧ G₂.fatChromaticNumber = 2) :=
  ⟨⟨Fin 2 × Fin n, inferInstance, ⟨(0, ⟨0, by omega⟩)⟩, crownBipartiteGraph n,
      connected_crownBipartiteGraph (by omega), chromaticNumber_crownBipartiteGraph (by omega),
      fatChromaticNumber_crownBipartiteGraph (by omega)⟩,
   ⟨CliquePendantVert n, inferInstance, ⟨Sum.inl ⟨0, by omega⟩⟩,
      cliquePendantTrianglesGraph n, connected_cliquePendantTrianglesGraph (by omega),
      chromaticNumber_cliquePendantTrianglesGraph (by omega),
      fatChromaticNumber_cliquePendantTrianglesGraph hn_odd hn⟩⟩

/-- There exists a sequence of finite nonempty connected simple graphs `G n`
(`crownBipartiteGraph (2 * n + 5)`) with `χ(G n) = 2` for all `n` whose FAT chromatic numbers
`χ^FAT(G n)` diverge to `+∞` (Remark 4, Questions `\label{Q2}` and `\label{Q4}`). -/
theorem exists_seq_connected_chromaticNumber_two_tendsto_fatChromaticNumber :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (G : ∀ n, SimpleGraph (V n)),
      (∀ n, (G n).Connected) ∧
      (∀ n, (G n).chromaticNumber = 2) ∧
      Filter.Tendsto (fun n ↦ (G n).fatChromaticNumber) Filter.atTop Filter.atTop := by
  refine ⟨fun n ↦ Fin 2 × Fin (2 * n + 5), fun _ ↦ inferInstance,
    fun n ↦ ⟨(0, ⟨0, by omega⟩)⟩, fun n ↦ crownBipartiteGraph (2 * n + 5),
    fun n ↦ connected_crownBipartiteGraph (by omega),
    fun n ↦ chromaticNumber_crownBipartiteGraph (by omega), ?_⟩
  have heq : (fun n ↦ (crownBipartiteGraph (2 * n + 5)).fatChromaticNumber) =
      fun n ↦ 2 * n + 5 := funext fun n ↦ fatChromaticNumber_crownBipartiteGraph (by omega)
  rw [heq]
  exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- Universe-polymorphic negative resolution of Question `\label{Q2}` on connected graphs: for
every universe `u`, there is no function `f : ℕ → ℝ` bounding `χ^FAT(G)` in terms of `χ(G)`
across all finite nonempty connected simple graphs `G` on `Type u`. -/
theorem not_exists_bound_fatChromaticNumber_of_chromaticNumber_connected_univ.{u} :
    ¬ ∃ f : ℕ → ℝ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.Connected → (G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat := by
  rintro ⟨f, hf⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (f 2)
  let G : SimpleGraph (ULift.{u} (Fin 2 × Fin (2 * k + 5))) :=
    (crownBipartiteGraph (2 * k + 5)).comap ULift.down
  let φ : G ≃g crownBipartiteGraph (2 * k + 5) :=
    { Equiv.ulift with map_rel_iff' := Iff.rfl }
  have hne : Nonempty (ULift.{u} (Fin 2 × Fin (2 * k + 5))) :=
    ⟨ULift.up (0, ⟨0, by omega⟩)⟩
  have hle := hf (ULift.{u} (Fin 2 × Fin (2 * k + 5))) G
    (connected_of_iso φ (connected_crownBipartiteGraph (by omega)))
  rw [φ.fatChromaticNumber_eq, fatChromaticNumber_crownBipartiteGraph (by omega),
    chromaticNumber_congr φ, chromaticNumber_crownBipartiteGraph (by omega)] at hle
  have htoNat : (2 : ℕ∞).toNat = 2 := rfl
  rw [htoNat] at hle
  have hcast : (k : ℝ) ≤ ((2 * k + 5 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2 * k + 5 by omega)
  linarith

/-- There is no function `f : ℕ → ℝ` bounding `χ^FAT(G)` in terms of `χ(G)` across all finite
nonempty connected simple graphs `G` (Remark 4, Question `\label{Q2}`). -/
theorem not_exists_bound_fatChromaticNumber_of_chromaticNumber_connected :
    ¬ ∃ f : ℕ → ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.Connected → (G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat :=
  not_exists_bound_fatChromaticNumber_of_chromaticNumber_connected_univ.{0}

/-- There exists a sequence of finite nonempty connected simple graphs `H n`
(`cliquePendantTrianglesGraph (2 * n + 5)`) with `χ^FAT(H n) = 2` for all `n` whose chromatic
numbers `χ(H n)` diverge to `+∞` (Remark 4, Questions `\label{Q3}` and `\label{Q5}`). -/
theorem exists_seq_connected_fatChromaticNumber_two_tendsto_chromaticNumber :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (H : ∀ n, SimpleGraph (V n)),
      (∀ n, (H n).Connected) ∧
      (∀ n, (H n).fatChromaticNumber = 2) ∧
      Filter.Tendsto (fun n ↦ (H n).chromaticNumber.toNat) Filter.atTop Filter.atTop := by
  refine ⟨fun n ↦ CliquePendantVert (2 * n + 5), fun _ ↦ inferInstance,
    fun n ↦ ⟨Sum.inl ⟨0, by omega⟩⟩, fun n ↦ cliquePendantTrianglesGraph (2 * n + 5),
    fun n ↦ connected_cliquePendantTrianglesGraph (by omega),
    fun n ↦ fatChromaticNumber_cliquePendantTrianglesGraph ⟨n + 2, by omega⟩ (by omega), ?_⟩
  have heq : (fun n ↦ (cliquePendantTrianglesGraph (2 * n + 5)).chromaticNumber.toNat) =
      fun n ↦ 2 * n + 5 := funext fun n ↦ by
    rw [chromaticNumber_cliquePendantTrianglesGraph (by omega), ENat.toNat_natCast]
  rw [heq]
  exact Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- Universe-polymorphic negative resolution of Question `\label{Q3}` on connected graphs: for
every universe `u`, there is no function `g : ℕ → ℝ` bounding `χ(G)` in terms of `χ^FAT(G)`
across all finite nonempty connected simple graphs `G` on `Type u`. -/
theorem not_exists_bound_chromaticNumber_of_fatChromaticNumber_connected_univ.{u} :
    ¬ ∃ g : ℕ → ℝ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.Connected → (G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (g 2)
  let H : SimpleGraph (ULift.{u} (CliquePendantVert (2 * k + 5))) :=
    (cliquePendantTrianglesGraph (2 * k + 5)).comap ULift.down
  let φ : H ≃g cliquePendantTrianglesGraph (2 * k + 5) :=
    { Equiv.ulift with map_rel_iff' := Iff.rfl }
  have hne : Nonempty (ULift.{u} (CliquePendantVert (2 * k + 5))) :=
    ⟨ULift.up (Sum.inl ⟨0, by omega⟩)⟩
  have hle := hg (ULift.{u} (CliquePendantVert (2 * k + 5))) H
    (connected_of_iso φ (connected_cliquePendantTrianglesGraph (by omega)))
  rw [φ.fatChromaticNumber_eq,
    fatChromaticNumber_cliquePendantTrianglesGraph ⟨k + 2, by omega⟩ (by omega),
    chromaticNumber_congr φ, chromaticNumber_cliquePendantTrianglesGraph (by omega),
    ENat.toNat_natCast] at hle
  have hcast : (k : ℝ) ≤ ((2 * k + 5 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2 * k + 5 by omega)
  linarith

/-- There is no function `g : ℕ → ℝ` bounding `χ(G)` in terms of `χ^FAT(G)` across all finite
nonempty connected simple graphs `G` (Remark 4, Question `\label{Q3}`). -/
theorem not_exists_bound_chromaticNumber_of_fatChromaticNumber_connected :
    ¬ ∃ g : ℕ → ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.Connected → (G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber :=
  not_exists_bound_chromaticNumber_of_fatChromaticNumber_connected_univ.{0}

/-- For every integer `M`, there exists a finite nonempty connected simple graph `G` with
`M < χ^FAT(G) - χ(G)` (Remark 4, Question `\label{Q1}`). -/
theorem unbounded_fatChromaticNumber_sub_chromaticNumber_connected (M : ℤ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.Connected ∧ M < (G.fatChromaticNumber : ℤ) - (G.chromaticNumber.toNat : ℤ) := by
  let k := M.toNat
  refine ⟨Fin 2 × Fin (2 * k + 5), inferInstance, ⟨(0, ⟨0, by omega⟩)⟩,
    crownBipartiteGraph (2 * k + 5), connected_crownBipartiteGraph (by omega), ?_⟩
  rw [fatChromaticNumber_crownBipartiteGraph (by omega),
    chromaticNumber_crownBipartiteGraph (by omega)]
  have htoNat : (2 : ℕ∞).toNat = 2 := rfl
  rw [htoNat]
  omega

/-- For every integer `M`, there exists a finite nonempty connected simple graph `H` with
`M < χ(H) - χ^FAT(H)` (Remark 4, Question `\label{Q1}`). -/
theorem unbounded_chromaticNumber_sub_fatChromaticNumber_connected (M : ℤ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      H.Connected ∧ M < (H.chromaticNumber.toNat : ℤ) - (H.fatChromaticNumber : ℤ) := by
  let k := M.toNat
  refine ⟨CliquePendantVert (2 * k + 5), inferInstance,
    ⟨Sum.inl ⟨0, by omega⟩⟩, cliquePendantTrianglesGraph (2 * k + 5),
    connected_cliquePendantTrianglesGraph (by omega), ?_⟩
  rw [fatChromaticNumber_cliquePendantTrianglesGraph ⟨k + 2, by omega⟩ (by omega),
    chromaticNumber_cliquePendantTrianglesGraph (by omega), ENat.toNat_natCast]
  omega

/-- Concrete intended-domain witness at `n = 5` simultaneously verifying connectedness, regularity,
minimum degree, chromatic number, FAT chromatic number, and non-FAT-`3`-colorability on
`crownBipartiteGraph 5` ($K_{5,5} - M$, $10$ vertices) and `cliquePendantTrianglesGraph 5` ($K_5$
with two pendant triangles per clique vertex, $25$ vertices). -/
theorem connected_intended_domain_witness_five :
    Odd 5 ∧ 5 ≤ 5 ∧
      (crownBipartiteGraph 5).Connected ∧
      (crownBipartiteGraph 5).IsRegularOfDegree 4 ∧
      (crownBipartiteGraph 5).minDegree = 4 ∧
      (crownBipartiteGraph 5).chromaticNumber = 2 ∧
      (crownBipartiteGraph 5).fatChromaticNumber = 5 ∧
      (cliquePendantTrianglesGraph 5).Connected ∧
      (@SimpleGraph.minDegree _ (cliquePendantTrianglesGraph 5) _ (Classical.decRel _)) = 2 ∧
      (cliquePendantTrianglesGraph 5).chromaticNumber = 5 ∧
      (cliquePendantTrianglesGraph 5).fatChromaticNumber = 2 ∧
      ¬ (cliquePendantTrianglesGraph 5).IsFairTolerantColorable 3 := by
  have h15 : 1 ≤ 5 := by omega
  have h25 : 2 ≤ 5 := by omega
  have h35 : 3 ≤ 5 := by omega
  exact ⟨⟨2, rfl⟩, le_rfl,
    connected_crownBipartiteGraph h35,
    isRegularOfDegree_crownBipartiteGraph 5,
    minDegree_crownBipartiteGraph h15,
    chromaticNumber_crownBipartiteGraph h25,
    fatChromaticNumber_crownBipartiteGraph h35,
    connected_cliquePendantTrianglesGraph h15,
    @minDegree_cliquePendantTrianglesGraph 5 ⟨2, rfl⟩ h35 (Classical.decRel _),
    chromaticNumber_cliquePendantTrianglesGraph h35,
    fatChromaticNumber_cliquePendantTrianglesGraph ⟨2, rfl⟩ le_rfl,
    not_isFairTolerantColorable_three_cliquePendantTrianglesGraph le_rfl⟩

end ConnectedMainResults

end Papers.arxiv_2511_14871

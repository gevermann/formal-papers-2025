module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carrion, Melissa M. Fuentes,
   Zaphenath Joseph, Alexander Nappo, "EKR-Type Theorems for Pendant Graph Constructions",
   arXiv:2510.22103v1, https://arxiv.org/abs/2510.22103v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22103.Defs

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# The Bollobás–Leader Theorem for Disjoint Cliques $n K_m$

This module formalizes the enumeration of independent `r`-sets and the Bollobás–Leader
Erdős–Ko–Rado bound for the disjoint union $n K_m$ (`disjointCliques n m`) of `n` complete graphs
$K_m$ under standard Lean axioms:

1. **Exact independence enumeration**: proves
   `#(indepFinsets (disjointCliques n m) r) = m ^ r * n.choose r` by induction on `n` via
   base-slice deletion embeddings (`card_indepFinsets_disjointCliques`).
2. **Bollobás–Leader theorem on $n K_m$**: for `2 ≤ m` and `1 ≤ r ≤ n`, proves that every
   intersecting `r`-independent family `𝒜` of `disjointCliques n m` satisfies
   `#𝒜 ≤ m ^ (r - 1) * (n - 1).choose (r - 1)` (`bollobas_leader_disjointCliques`) via Katona's
   cyclic-arc intersection bound (`Finset.card_filter_finCyclicArc_le`) averaged over the transitive
   wreath-product automorphism action $S_n \wr S_m$ on `indepFinsets (disjointCliques n m) r`.
3. **Unified `1 ≤ m` bound**: combines the classical Erdős–Ko–Rado bound (`m = 1`) with
   Bollobás–Leader (`2 ≤ m`) for all `1 ≤ m`, `1 ≤ r`, and `2 * r ≤ n`
   (`card_le_disjointCliques_of_two_mul_le`).

## Main declarations

- `Papers.arxiv_2510_22103.card_indepFinsets_disjointCliques`
- `Papers.arxiv_2510_22103.bollobas_leader_disjointCliques`
- `Papers.arxiv_2510_22103.card_le_disjointCliques_of_two_mul_le`

## Source correspondence

From `arXiv:2510.22103v1`, Section 3:

- Theorem 3: `bollobas_leader_disjointCliques`, supported by
  `card_indepFinsets_disjointCliques` and extended to `1 ≤ m` under `2 * r ≤ n` in
  `card_le_disjointCliques_of_two_mul_le`.

## Formalization notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_22103

section PullbackHelpers

private def pullbackFinset {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (A : Finset β) : Finset α :=
  Finset.univ.filter (fun x ↦ e x ∈ A)

private lemma mem_pullbackFinset {α β : Type*} [Fintype α] [DecidableEq β] {e : α ↪ β}
    {A : Finset β} {x : α} : x ∈ pullbackFinset e A ↔ e x ∈ A := by simp [pullbackFinset]

private lemma map_pullbackFinset_of_subset_range {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α ↪ β} {A : Finset β} (hA : ∀ y ∈ A, ∃ x : α, e x = y) :
    (pullbackFinset e A).map e = A := by
  ext y; simp only [Finset.mem_map, mem_pullbackFinset]
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ let ⟨x, hx⟩ := hA y hy; ⟨x, hx ▸ hy, hx⟩⟩

private lemma isNIndepSet_map_iff_of_adj_iff {α β : Type*} {H : SimpleGraph α}
    {G : SimpleGraph β} {e : α ↪ β} (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y)
    {r : ℕ} {B : Finset α} : G.IsNIndepSet r (B.map e) ↔ H.IsNIndepSet r B := by
  rw [SimpleGraph.isNIndepSet_iff, SimpleGraph.isNIndepSet_iff, Finset.card_map]
  refine and_congr_left fun _ ↦ ⟨fun h x hx y hy hxy ha ↦ ?_, fun h u hu v hv huv ha ↦ ?_⟩
  · exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hx))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hy)) (e.injective.ne hxy) (hadj.mpr ha)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact h hx hy (fun hxy ↦ huv (congrArg e hxy)) (hadj.mp ha)

private lemma pullback_mem_indepFinsets_of_map_eq {α β : Type*} [Fintype α] [DecidableEq β]
    {H : SimpleGraph α} {G : SimpleGraph β} {e : α ↪ β}
    (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y) {s : ℕ} {S : Finset β}
    (hind : G.IsIndepSet (S : Set β)) (hcard : #S = s)
    (hmap : (pullbackFinset e S).map e = S) : pullbackFinset e S ∈ indepFinsets H s := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, ← isNIndepSet_map_iff_of_adj_iff hadj, hmap,
    SimpleGraph.isNIndepSet_iff]
  exact ⟨hind, hcard⟩

private lemma isNIndepSet_insert_map_of_no_adj {α β : Type*} [DecidableEq β] {H : SimpleGraph α}
    {G : SimpleGraph β} {e : α ↪ β} (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y)
    {q : β} (hq_not : ∀ x : α, e x ≠ q) (hq_nadj : ∀ x : α, ¬ G.Adj q (e x))
    {s : ℕ} {B : Finset α} (hB : H.IsNIndepSet s B) :
    G.IsNIndepSet (s + 1) (insert q (B.map e)) := by
  have hq_notMem : q ∉ B.map e := fun hm ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; hq_not x hx
  have hBmap := (isNIndepSet_map_iff_of_adj_iff hadj).mpr hB
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hq_notMem, Finset.card_map, hB.card_eq]⟩
  intro u hu v hv huv ha; rw [Finset.mem_coe, Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact huv rfl
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hv; exact hq_nadj y ha
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu; exact hq_nadj x ha.symm
  · exact hBmap.isIndepSet hu hv huv ha

private lemma card_filter_eq_card_of_map {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α ↪ β} {ℱ : Finset (Finset β)} {𝒢 : Finset (Finset α)}
    (hfwd : ∀ B ∈ 𝒢, B.map e ∈ ℱ)
    (hbwd : ∀ A ∈ ℱ, (∀ y ∈ A, ∃ x : α, e x = y) ∧
      ((pullbackFinset e A).map e = A → pullbackFinset e A ∈ 𝒢)) : #ℱ = #𝒢 := by
  symm; refine Finset.card_bij (fun B _ ↦ B.map e) hfwd
    (fun _ _ _ _ h ↦ Finset.map_injective e h) fun A hA ↦ ?_
  obtain ⟨hrng, hmem⟩ := hbwd A hA; have hmap := map_pullbackFinset_of_subset_range hrng
  exact ⟨pullbackFinset e A, hmem hmap, hmap⟩

private lemma card_eq_of_insert_map_bij {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α ↪ β} {q : β} (hq_not : ∀ x : α, e x ≠ q)
    {ℱ : Finset (Finset β)} {𝒢 : Finset (Finset α)}
    (hfwd : ∀ B ∈ 𝒢, insert q (B.map e) ∈ ℱ)
    (hbwd : ∀ A ∈ ℱ, q ∈ A ∧ (∀ y ∈ A.erase q, ∃ x : α, e x = y) ∧
      ((pullbackFinset e (A.erase q)).map e = A.erase q → pullbackFinset e (A.erase q) ∈ 𝒢)) :
    #ℱ = #𝒢 := by
  symm; refine Finset.card_bij (fun B _ ↦ insert q (B.map e)) hfwd ?_ ?_
  · intro B₁ _ B₂ _ heq
    have hnot (B : Finset α) : q ∉ B.map e := fun hm ↦
      let ⟨x, _, hx⟩ := Finset.mem_map.mp hm; hq_not x hx
    have her := congrArg (fun S ↦ S.erase q) heq
    rw [Finset.erase_insert (hnot B₁), Finset.erase_insert (hnot B₂)] at her
    exact Finset.map_injective e her
  · intro A hA; obtain ⟨hqA, hrng, hmem⟩ := hbwd A hA
    have hmap := map_pullbackFinset_of_subset_range hrng
    exact ⟨pullbackFinset e (A.erase q), hmem hmap, by rw [hmap, Finset.insert_erase hqA]⟩

private lemma card_indepStar_eq_card_indepFinsets_of_link {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {H : SimpleGraph α} {G : SimpleGraph β} {e : α ↪ β}
    (hadj : ∀ {x y : α}, G.Adj (e x) (e y) ↔ H.Adj x y) {q : β}
    (hq_not : ∀ x : α, e x ≠ q) (hq_nadj : ∀ x : α, ¬ G.Adj q (e x)) {r : ℕ} (hr : 1 ≤ r)
    (hrange : ∀ A ∈ indepFinsets G r, q ∈ A → ∀ y ∈ A.erase q, ∃ x : α, e x = y) :
    #(indepStar G r q) = #(indepFinsets H (r - 1)) := by
  refine card_eq_of_insert_map_bij hq_not (fun B hB ↦ ?_) (fun A hA ↦ ?_)
  · have hsub : r - 1 + 1 = r := by omega
    rw [SimpleGraph.mem_indepStar_iff, ← hsub]
    exact ⟨isNIndepSet_insert_map_of_no_adj hadj hq_not hq_nadj
      (SimpleGraph.mem_indepSetsOfCard_iff.mp hB), Finset.mem_insert_self _ _⟩
  · obtain ⟨hAind, hqA⟩ := SimpleGraph.mem_indepStar_iff.mp hA
    have her_card : #(A.erase q) = r - 1 := by
      have := Finset.card_erase_add_one hqA; have := hAind.card_eq; omega
    exact ⟨hqA, hrange A (SimpleGraph.mem_indepSetsOfCard_iff.mpr hAind) hqA, fun hmap ↦
      pullback_mem_indepFinsets_of_map_eq hadj
        (hAind.isIndepSet.mono fun _ hx ↦ Finset.mem_of_mem_erase hx) her_card hmap⟩

end PullbackHelpers

/-! ### 1. Disjoint cliques $n K_m$ and the Bollobás–Leader theorem -/

section DisjointCliques

private lemma isIndepSet_disjointCliques_iff {n m : ℕ} {A : Finset (Fin n × Fin m)} :
    (disjointCliques n m).IsIndepSet (A : Set (Fin n × Fin m)) ↔
      ∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → p.1 = q.1 → p = q :=
  ⟨fun h p hp q hq hpq1 ↦ by
    by_contra hpq
    exact h hp hq hpq
      ((SimpleGraph.uniformDisjointCliques_adj p q).mpr ⟨hpq1, fun h2 ↦ hpq (Prod.ext hpq1 h2)⟩),
   fun h _ hp _ hq hpq hadj ↦
     hpq (h hp hq ((SimpleGraph.uniformDisjointCliques_adj _ _).mp hadj).1)⟩

private lemma mem_indepFinsets_disjointCliques_iff {n m r : ℕ} {A : Finset (Fin n × Fin m)} :
    A ∈ indepFinsets (disjointCliques n m) r ↔
      (∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → p.1 = q.1 → p = q) ∧ #A = r := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff,
    isIndepSet_disjointCliques_iff]

private def succProdEmb (n m : ℕ) : Fin n × Fin m ↪ Fin (n + 1) × Fin m where
  toFun p := (p.1.succ, p.2)
  inj' _ _ h := Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2

@[simp] private lemma succProdEmb_apply (n m : ℕ) (p : Fin n × Fin m) :
    succProdEmb n m p = (p.1.succ, p.2) := rfl

private lemma succProdEmb_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (disjointCliques (n + 1) m).Adj (succProdEmb n m x) (succProdEmb n m y) ↔
      (disjointCliques n m).Adj x y := by simp

/-- The family $\mathcal{I}^{(r)}(n K_m)$ of `r`-element independent sets in the disjoint union of
`n` cliques $K_m$ has cardinality $m^r \binom{n}{r}$. -/
theorem card_indepFinsets_disjointCliques (n m r : ℕ) :
    #(indepFinsets (disjointCliques n m) r) = m ^ r * n.choose r := by
  induction n generalizing r with
  | zero =>
    rcases r with _ | r
    · simp
    · have hemp : indepFinsets (disjointCliques 0 m) (r + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro A hA
        obtain ⟨⟨i, _⟩, -⟩ := Finset.card_pos.mp
          (by rw [(SimpleGraph.mem_indepSetsOfCard_iff.mp hA).card_eq]; omega)
        exact Fin.elim0 i
      simp [hemp]
  | succ n ih =>
    rcases r with _ | r
    · simp
    · classical
      let ℐ := indepFinsets (disjointCliques (n + 1) m) (r + 1)
      let P : Finset (Fin (n + 1) × Fin m) → Prop := fun A ↦ ∃ j : Fin m, (0, j) ∈ A
      have hsplit := (ℐ.card_filter_add_card_filter_not P).symm
      have hcard0 : #(ℐ.filter (fun A ↦ ¬ P A)) = #(indepFinsets (disjointCliques n m) (r + 1)) :=
        card_filter_eq_card_of_map (e := succProdEmb n m)
          (fun B hB ↦ Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_indepSetsOfCard_iff.mpr
              ((isNIndepSet_map_iff_of_adj_iff succProdEmb_adj_iff).mpr
                (SimpleGraph.mem_indepSetsOfCard_iff.mp hB)), fun ⟨_, hj⟩ ↦
              let ⟨p', _, hp'⟩ := Finset.mem_map.mp hj
              Fin.succ_ne_zero p'.1 (congrArg Prod.fst hp')⟩)
          (fun A hA ↦ by
            obtain ⟨hAℐ, hnotP⟩ := Finset.mem_filter.mp hA
            have hA' := SimpleGraph.mem_indepSetsOfCard_iff.mp hAℐ
            refine ⟨fun y hy ↦ ?_, fun hm ↦ pullback_mem_indepFinsets_of_map_eq
              succProdEmb_adj_iff hA'.isIndepSet hA'.card_eq hm⟩
            have hy0 : y.1 ≠ 0 := fun h0 ↦
              hnotP ⟨y.2, (Prod.ext h0.symm rfl : ((0 : Fin (n + 1)), y.2) = y) ▸ hy⟩
            obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hy0
            exact ⟨(k, y.2), Prod.ext hk.symm rfl⟩)
      have hcard1 : #(ℐ.filter P) = m * #(indepFinsets (disjointCliques n m) r) := by
        have hunion : ℐ.filter P = Finset.univ.biUnion
            (fun j : Fin m ↦ indepStar (disjointCliques (n + 1) m) (r + 1) (0, j)) := by
          ext A; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
            SimpleGraph.mem_indepStar_iff, ℐ, SimpleGraph.mem_indepSetsOfCard_iff, P]
          exact ⟨fun ⟨h1, j, hj⟩ ↦ ⟨j, h1, hj⟩, fun ⟨j, h1, hj⟩ ↦ ⟨h1, j, hj⟩⟩
        rw [hunion, Finset.card_biUnion]
        · have hst : ∀ j : Fin m, #(indepStar (disjointCliques (n + 1) m) (r + 1) (0, j)) =
              #(indepFinsets (disjointCliques n m) r) := fun j ↦ by
            refine card_indepStar_eq_card_indepFinsets_of_link
              (e := succProdEmb n m) succProdEmb_adj_iff
              (fun p h ↦ Fin.succ_ne_zero p.1 (by simpa using congrArg Prod.fst h))
              (fun p ha ↦ Fin.succ_ne_zero p.1
                (by simpa using ((SimpleGraph.uniformDisjointCliques_adj _ _).mp ha).1.symm))
              (by omega) fun A hA hjA y hy ↦ ?_
            have hA' := mem_indepFinsets_disjointCliques_iff.mp hA
            have hy0 : y.1 ≠ 0 := fun h0 ↦
              Finset.ne_of_mem_erase hy (hA'.1 (Finset.mem_of_mem_erase hy) hjA h0)
            obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hy0
            exact ⟨(k, y.2), Prod.ext hk.symm rfl⟩
          rw [Finset.sum_congr rfl fun j _ ↦ hst j, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, Nat.nsmul_eq_mul]
        · intro j₁ _ j₂ _ hj; change Disjoint _ _; rw [Finset.disjoint_left]; intro A h1 h2
          have hA := mem_indepFinsets_disjointCliques_iff.mp
            (SimpleGraph.mem_indepSetsOfCard_iff.mpr (SimpleGraph.mem_indepStar_iff.mp h1).1)
          exact hj (Prod.mk.inj
            (hA.1 (SimpleGraph.mem_indepStar_iff.mp h1).2
              (SimpleGraph.mem_indepStar_iff.mp h2).2 rfl)).2
      rw [hsplit, hcard1, hcard0, ih r, ih (r + 1), Nat.choose_succ_succ]; ring

private abbrev WreathPerm (n m : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n → Equiv.Perm (Fin m))

private def wreathAct {n m : ℕ} (g : WreathPerm n m) : Equiv.Perm (Fin n × Fin m) where
  toFun x := (g.1 x.1, g.2 x.1 x.2)
  invFun y := (g.1.symm y.1, (g.2 (g.1.symm y.1)).symm y.2)
  left_inv x := by rcases x with ⟨p, q⟩; simp
  right_inv y := by rcases y with ⟨p, q⟩; simp

private def wreathMul {n m : ℕ} (h g : WreathPerm n m) : WreathPerm n m :=
  (g.1.trans h.1, fun p ↦ (g.2 p).trans (h.2 (g.1 p)))
private def wreathInv {n m : ℕ} (h : WreathPerm n m) : WreathPerm n m :=
  (h.1.symm, fun p ↦ (h.2 (h.1.symm p)).symm)
private def wreathMulLeft {n m : ℕ} (h : WreathPerm n m) : WreathPerm n m ≃ WreathPerm n m where
  toFun g := wreathMul h g
  invFun g := wreathMul (wreathInv h) g
  left_inv g := by rcases g with ⟨π, σ⟩; ext p q <;> simp [wreathMul, wreathInv]
  right_inv g := by rcases g with ⟨π, σ⟩; ext p q <;> simp [wreathMul, wreathInv]
private lemma map_wreathAct_comp {n m : ℕ} (h g : WreathPerm n m) (A : Finset (Fin n × Fin m)) :
    (A.map (wreathAct g).toEmbedding).map (wreathAct h).toEmbedding =
      A.map (wreathAct (wreathMul h g)).toEmbedding := by
  ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩,
    by rintro ⟨z, hz, rfl⟩; exact ⟨wreathAct g z, ⟨z, hz, rfl⟩, rfl⟩⟩

private lemma mem_indepFinsets_map_wreathAct {n m r : ℕ} (g : WreathPerm n m)
    {A : Finset (Fin n × Fin m)} (hA : A ∈ indepFinsets (disjointCliques n m) r) :
    A.map (wreathAct g).toEmbedding ∈ indepFinsets (disjointCliques n m) r := by
  rw [mem_indepFinsets_disjointCliques_iff] at hA ⊢
  refine ⟨fun x hx y hy hxy1 ↦ ?_, by rw [Finset.card_map, hA.2]⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
  exact congrArg (wreathAct g) (hA.1 hp hq (g.1.injective hxy1))

private def cyclicGridEquiv {n m : ℕ} (hn : 0 < n) : Fin (m * n) ≃ Fin n × Fin m where
  toFun t := (⟨t.val % n, Nat.mod_lt _ hn⟩, ⟨t.val / n, (Nat.div_lt_iff_lt_mul hn).mpr t.isLt⟩)
  invFun x := ⟨n * x.2.val + x.1.val, by
    calc n * x.2.val + x.1.val < n * x.2.val + n := Nat.add_lt_add_left x.1.isLt _
      _ = n * (x.2.val + 1) := (Nat.mul_succ n x.2.val).symm
      _ ≤ n * m := Nat.mul_le_mul_left n x.2.isLt
      _ = m * n := Nat.mul_comm n m⟩
  left_inv t := Fin.ext (Nat.div_add_mod t.val n)
  right_inv x := by
    rcases x with ⟨p, q⟩; ext
    · dsimp only; rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt p.isLt]
    · dsimp only; rw [Nat.mul_add_div hn, Nat.div_eq_of_lt p.isLt, add_zero]

private def wreathArc {n m : ℕ} (hn : 0 < n) (r : ℕ) (g : WreathPerm n m) (a : Fin (m * n)) :
    Finset (Fin n × Fin m) :=
  ((PaperLib.Finset.finCyclicArc (m * n) r a).map (cyclicGridEquiv hn).toEmbedding).map
    (wreathAct g).toEmbedding

private lemma add_mod_eq_ite_lt {n c k : ℕ} (hc : c < n) (hk : k < n) :
    (c + k) % n = if c + k < n then c + k else c + k - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show c + k = c + k - n + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma wreathArc_mem_indepFinsets {n m r : ℕ} (hn : 0 < n) (hmn : r ≤ m * n)
    (hrn : r ≤ n) (g : WreathPerm n m) (a : Fin (m * n)) :
    wreathArc hn r g a ∈ indepFinsets (disjointCliques n m) r := by
  refine mem_indepFinsets_map_wreathAct g (mem_indepFinsets_disjointCliques_iff.mpr
    ⟨fun x hx y hy hxy1 ↦ ?_, by rw [Finset.card_map, PaperLib.Finset.card_finCyclicArc hmn a]⟩)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨i, hi⟩ := PaperLib.Finset.mem_finCyclicArc.mp hu
  obtain ⟨j, hj⟩ := PaperLib.Finset.mem_finCyclicArc.mp hv
  have hmod : u.val % n = v.val % n := congrArg Fin.val hxy1
  rw [← hi, ← hj, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left n m),
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left n m)] at hmod
  have hmod' : (a.val % n + i.val) % n = (a.val % n + j.val) % n := by
    rwa [Nat.mod_add_mod, Nat.mod_add_mod]
  rw [add_mod_eq_ite_lt (Nat.mod_lt _ hn) (i.isLt.trans_le hrn),
    add_mod_eq_ite_lt (Nat.mod_lt _ hn) (j.isLt.trans_le hrn)] at hmod'
  have hij : i = j := Fin.ext (by split_ifs at hmod' <;> omega)
  subst hij; exact congrArg (cyclicGridEquiv hn) (Fin.ext (hi.symm.trans hj))

private lemma exists_perm_finset_eq {n r : ℕ} {S T : Finset (Fin n)} (hS : #S = r) (hT : #T = r) :
    ∃ π : Equiv.Perm (Fin n), ∀ x ∈ S, π x ∈ T := by
  have hc1 : Fintype.card {x : Fin n // x ∈ S} = Fintype.card {x : Fin n // x ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, hS, hT]
  have hc2 : Fintype.card {x : Fin n // x ∉ S} = Fintype.card {x : Fin n // x ∉ T} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (· ∈ S)
    have h2 := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (· ∈ T)
    have hf (U : Finset (Fin n)) : (Finset.univ : Finset (Fin n)).filter (· ∈ U) = U := by
      ext x; simp
    rw [hf S, hS] at h1; rw [hf T, hT] at h2; omega
  let splitEquiv (U : Finset (Fin n)) : {x : Fin n // x ∈ U} ⊕ {x : Fin n // x ∉ U} ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      left_inv := by rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> simp [hx]
      right_inv := fun x ↦ by by_cases hx : x ∈ U <;> simp [hx] }
  let e₁ := Fintype.equivOfCardEq hc1
  let π : Equiv.Perm (Fin n) := (splitEquiv S).symm.trans
    ((Equiv.sumCongr e₁ (Fintype.equivOfCardEq hc2)).trans (splitEquiv T))
  refine ⟨π, fun x hx ↦ ?_⟩
  have hsymm : (splitEquiv S).symm x = Sum.inl ⟨x, hx⟩ := by simp [splitEquiv, hx]
  change splitEquiv T (Equiv.sumCongr e₁ _ ((splitEquiv S).symm x)) ∈ T
  rw [hsymm]; exact (e₁ ⟨x, hx⟩).2

private lemma exists_wreathPerm_map_eq {n m r : ℕ} {A B : Finset (Fin n × Fin m)}
    (hA : A ∈ indepFinsets (disjointCliques n m) r)
    (hB : B ∈ indepFinsets (disjointCliques n m) r) :
    ∃ h : WreathPerm n m, A.map (wreathAct h).toEmbedding = B := by
  rw [mem_indepFinsets_disjointCliques_iff] at hA hB
  let S_A := A.image Prod.fst; let S_B := B.image Prod.fst
  have hSA : #S_A = r := by rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ hA.1 hp hq h), hA.2]
  have hSB : #S_B = r := by rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ hB.1 hp hq h), hB.2]
  obtain ⟨π, hπ⟩ := exists_perm_finset_eq hSA hSB
  have hexA : ∀ p ∈ S_A, ∃ q : Fin m, (p, q) ∈ A := fun p hp ↦
    let ⟨x, hxA, hx⟩ := Finset.mem_image.mp hp; ⟨x.2, hx ▸ hxA⟩
  have hexB : ∀ p ∈ S_B, ∃ q : Fin m, (p, q) ∈ B := fun p hp ↦
    let ⟨y, hyB, hy⟩ := Finset.mem_image.mp hp; ⟨y.2, hy ▸ hyB⟩
  let σ : Fin n → Equiv.Perm (Fin m) := fun p ↦
    if hp : p ∈ S_A then Equiv.swap (hexA p hp).choose (hexB (π p) (hπ p hp)).choose
    else Equiv.refl (Fin m)
  refine ⟨(π, σ), Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, hA.2, hB.2])⟩
  intro y hy; obtain ⟨⟨p, q⟩, hpqA, rfl⟩ := Finset.mem_map.mp hy
  have hpSA : p ∈ S_A := Finset.mem_image_of_mem Prod.fst hpqA
  have hq_eq : q = (hexA p hpSA).choose :=
    congrArg Prod.snd (hA.1 hpqA (hexA p hpSA).choose_spec rfl)
  change (π p, σ p q) ∈ B
  have hσ : σ p q = (hexB (π p) (hπ p hpSA)).choose := by
    simp only [σ, hpSA, ↓reduceDIte]; rw [hq_eq, Equiv.swap_apply_left]
  rw [hσ]; exact (hexB (π p) (hπ p hpSA)).choose_spec

/-- **Bollobás–Leader Theorem on Disjoint Cliques**: for `2 ≤ m` and `1 ≤ r ≤ n`, every
intersecting `r`-independent family `𝒜` of `disjointCliques n m` ($n K_m$) has cardinality at most
$m^{r - 1} \binom{n - 1}{r - 1}$. -/
theorem bollobas_leader_disjointCliques {m r n : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrn : r ≤ n)
    {𝒜 : Finset (Finset (Fin n × Fin m))}
    (h𝒜 : IsIntersectingIndep (disjointCliques n m) r 𝒜) :
    #𝒜 ≤ m ^ (r - 1) * (n - 1).choose (r - 1) := by
  have hn_pos : 0 < n := by omega
  have hmn_pos : 0 < m * n := Nat.mul_pos (by omega) hn_pos
  have h2r : 2 * r ≤ m * n := (Nat.mul_le_mul_left 2 hrn).trans (Nat.mul_le_mul_right n hm)
  have hr_mn : r ≤ m * n := by omega
  let incCount : Finset (Fin n × Fin m) → ℕ := fun A ↦
    #(Finset.univ.filter (fun p : WreathPerm n m × Fin (m * n) ↦ wreathArc hn_pos r p.1 p.2 = A))
  have hinc_eq : ∀ {A B}, A ∈ indepFinsets (disjointCliques n m) r →
      B ∈ indepFinsets (disjointCliques n m) r → incCount A = incCount B := by
    intro A B hA hB; obtain ⟨h, rfl⟩ := exists_wreathPerm_map_eq hA hB
    refine Finset.card_bij (fun p _ ↦ (wreathMul h p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨g, a⟩ hp; have hpa := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [wreathArc] at hpa ⊢; rw [← map_wreathAct_comp, hpa]
    · rintro ⟨g₁, a₁⟩ _ ⟨g₂, a₂⟩ _ heq
      exact Prod.ext ((wreathMulLeft h).injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
    · rintro ⟨g, a⟩ hp; have hpa := (Finset.mem_filter.mp hp).2
      refine ⟨((wreathMulLeft h).symm g, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Prod.ext ((wreathMulLeft h).apply_symm_apply g) rfl⟩
      apply Finset.map_injective (wreathAct h).toEmbedding
      dsimp only [wreathArc] at hpa ⊢; rw [map_wreathAct_comp]
      change wreathArc hn_pos r (wreathMulLeft h ((wreathMulLeft h).symm g)) a =
        A.map (wreathAct h).toEmbedding
      rwa [(wreathMulLeft h).apply_symm_apply g]
  let g₀ : WreathPerm n m := (Equiv.refl (Fin n), fun _ ↦ Equiv.refl (Fin m))
  let A₀ : Finset (Fin n × Fin m) := wreathArc hn_pos r g₀ ⟨0, hmn_pos⟩
  have hA₀ : A₀ ∈ indepFinsets (disjointCliques n m) r :=
    wreathArc_mem_indepFinsets hn_pos hr_mn hrn g₀ ⟨0, hmn_pos⟩
  let W : ℕ := incCount A₀
  have hsum_inc : ∀ (ℱ : Finset (Finset (Fin n × Fin m))),
      ℱ ⊆ indepFinsets (disjointCliques n m) r →
      #ℱ * W = ∑ p : WreathPerm n m × Fin (m * n),
        if wreathArc hn_pos r p.1 p.2 ∈ ℱ then 1 else 0 := fun ℱ hℱ ↦ by
    calc #ℱ * W
        = ∑ A ∈ ℱ, incCount A := by
          rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun A hA ↦ (hinc_eq (hℱ hA) hA₀).symm
      _ = ∑ A ∈ ℱ, ∑ p : WreathPerm n m × Fin (m * n),
            if wreathArc hn_pos r p.1 p.2 = A then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ by dsimp only [incCount]; rw [Finset.card_filter]
      _ = ∑ p : WreathPerm n m × Fin (m * n),
            ∑ A ∈ ℱ, if wreathArc hn_pos r p.1 p.2 = A then 1 else 0 := Finset.sum_comm
      _ = ∑ p : WreathPerm n m × Fin (m * n),
            if wreathArc hn_pos r p.1 p.2 ∈ ℱ then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_ite_eq _ _ _
  have htotal : #(indepFinsets (disjointCliques n m) r) * W =
      Fintype.card (WreathPerm n m) * (m * n) := by
    rw [hsum_inc _ (Finset.Subset.refl _)]
    calc (∑ p : WreathPerm n m × Fin (m * n),
            if wreathArc hn_pos r p.1 p.2 ∈ indepFinsets (disjointCliques n m) r then 1 else 0)
        = ∑ _p : WreathPerm n m × Fin (m * n), 1 := Finset.sum_congr rfl fun p _ ↦ by
          split_ifs with hmem
          · rfl
          · exact (hmem (wreathArc_mem_indepFinsets hn_pos hr_mn hrn p.1 p.2)).elim
      _ = Fintype.card (WreathPerm n m) * (m * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Nat.nsmul_eq_mul, mul_one]
  have hupper : #𝒜 * W ≤ Fintype.card (WreathPerm n m) * r := by
    rw [hsum_inc 𝒜 h𝒜.1, Fintype.sum_prod_type]
    calc (∑ g : WreathPerm n m, ∑ a : Fin (m * n), if wreathArc hn_pos r g a ∈ 𝒜 then 1 else 0)
        ≤ ∑ _g : WreathPerm n m, r := Finset.sum_le_sum fun g _ ↦ by
          rw [← Finset.card_filter]
          let emb := (cyclicGridEquiv hn_pos).toEmbedding.trans (wreathAct g).toEmbedding
          have h𝒞 : ({C : Finset (Fin (m * n)) | C.map emb ∈ 𝒜}).Intersecting :=
            fun C₁ hC₁ C₂ hC₂ hdisj ↦
              (isIntersectingIndep_iff_not_disjoint.mp h𝒜).2 hC₁ hC₂
                ((Finset.disjoint_map emb).mpr hdisj)
          refine le_trans (le_of_eq ?_) (PaperLib.Finset.card_filter_finCyclicArc_le h2r h𝒞)
          congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
            wreathArc, emb, Finset.map_map]
      _ = Fintype.card (WreathPerm n m) * r := by
          rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  have habs : n * (n - 1).choose (r - 1) = n.choose r * r := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hr] at h
  have hpow : m ^ r = m ^ (r - 1) * m := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (@Fintype.card_pos _ _ ⟨g₀⟩) hmn_pos)
  calc #𝒜 * (Fintype.card (WreathPerm n m) * (m * n))
      = #𝒜 * W * #(indepFinsets (disjointCliques n m) r) := by rw [← htotal]; ring
    _ ≤ (Fintype.card (WreathPerm n m) * r) * #(indepFinsets (disjointCliques n m) r) :=
        Nat.mul_le_mul_right _ hupper
    _ = Fintype.card (WreathPerm n m) * (m ^ r * (n.choose r * r)) := by
        rw [card_indepFinsets_disjointCliques]; ring
    _ = m ^ (r - 1) * (n - 1).choose (r - 1) *
          (Fintype.card (WreathPerm n m) * (m * n)) := by rw [← habs, hpow]; ring

/-- Unified intersecting `r`-independent family bound on `disjointCliques n m` for all `1 ≤ m`,
`1 ≤ r`, and `2 * r ≤ n`, combining classical Erdős–Ko–Rado (`m = 1`) with Bollobás–Leader
(`2 ≤ m`). -/
theorem card_le_disjointCliques_of_two_mul_le {m r n : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hn : 2 * r ≤ n) {𝒜 : Finset (Finset (Fin n × Fin m))}
    (h𝒜 : IsIntersectingIndep (disjointCliques n m) r 𝒜) :
    #𝒜 ≤ m ^ (r - 1) * (n - 1).choose (r - 1) := by
  by_cases hm2 : 2 ≤ m
  · exact bollobas_leader_disjointCliques hm2 hr (by omega) h𝒜
  · have hm1 : m = 1 := by omega
    subst hm1
    have hcard : Fintype.card (Fin n × Fin 1) = n := by simp
    simpa [hcard] using PaperLib.Finset.card_le_choose_pred_of_sized_intersecting hr
      (by rw [hcard]; exact hn) (SimpleGraph.IsIntersectingIndepFamily.sized h𝒜)
      (SimpleGraph.isIntersectingIndepFamily_iff.mp h𝒜).2

end DisjointCliques

end Papers.arxiv_2510_22103

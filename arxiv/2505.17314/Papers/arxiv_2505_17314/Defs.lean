module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.CharacteristicPoly
public import PaperLib.Combinatorics.Hypergraph.PartiteRegularity
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2505_17314.MatrixMul

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Shared Carriers, Word-RAM Encodings, Hypotheses, Signed Hypergraphs, and Boolean CSPs

Foundational definitions and algebraic/combinatorial infrastructure for `arXiv:2505.17314` under
standard Lean axioms:

1. **Canonical Word-RAM encodings (`listBaseCode`, `decodeBaseList`, `encodeUniformHypergraph`,
   `partiteVertexEquiv`, `encodePartiteHypergraph`, `encodeSimpleGraph`)**: sorted mixed-radix
   encodings of `h`-uniform hypergraphs, balanced `k`-partite hypergraphs, and simple graphs into
   `List ℕ` with `InputFits` certificates.
2. **Fine-grained Hyperclique Hypotheses (`hypercliqueTargetExp`, `PartiteHypercliqueConjecture`,
   `RegularPartiteHypercliqueConjecture`, `GeneralHypercliqueConjecture`)**: exact `Cslib.WordRAM`
   (`Basis.standard`) formulations of Hypothesis 2.2 (`article.tex:237–243`) and counting rates.
3. **Signed hypergraphs, template hypergraphs, and signed products (`SignedPartiteHypergraph`,
   `IsTemplate`, `signedProduct`)**: exact carriers for Section 3 (`article.tex:269–294`).
4. **Boolean constraint optimization (`ConstraintPred`, `ConstraintFamily`, `familyDegree`,
   `CSPInstance`, `encodeCSPInstance`, `maxCSPVal`, `minCSPVal`, `eval_eq_mvPolynomial_eval`,
   `symCharPoly3`, `symCharPoly2`, and Section 1.2 predicates)**: exact carriers and Observation
   4.4 / Observation 4.6 for Section 4 (`article.tex:452–529`).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Base-`B` Tuple Coding and Canonical Hypergraph / Graph Word-RAM Encodings -/

/-- Little-endian base-`B` integer code of a list of natural digits. -/
@[expose] def listBaseCode (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * listBaseCode B xs

/-- `listBaseCode B [] = 0`. -/
@[simp] theorem listBaseCode_nil (B : ℕ) : listBaseCode B [] = 0 := rfl

/-- `listBaseCode B (x :: xs) = x + B * listBaseCode B xs`. -/
@[simp] theorem listBaseCode_cons (B x : ℕ) (xs : List ℕ) :
    listBaseCode B (x :: xs) = x + B * listBaseCode B xs := rfl

/-- Decode an `h`-digit little-endian base-`B` integer code into `List ℕ` of length `h`. -/
@[expose] def decodeBaseList (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | h + 1, c => (c % B) :: decodeBaseList B h (c / B)

/-- `decodeBaseList B 0 c = []`. -/
@[simp] theorem decodeBaseList_zero (B c : ℕ) : decodeBaseList B 0 c = [] := rfl

/-- `decodeBaseList B (h + 1) c = (c % B) :: decodeBaseList B h (c / B)`. -/
@[simp] theorem decodeBaseList_succ (B h c : ℕ) :
    decodeBaseList B (h + 1) c = (c % B) :: decodeBaseList B h (c / B) := rfl

/-- `decodeBaseList B h c` always has length `h`. -/
@[simp] theorem length_decodeBaseList (B h c : ℕ) :
    (decodeBaseList B h c).length = h := by
  induction h generalizing c with
  | zero => rfl
  | succ h ih => simp [decodeBaseList, ih]

/-- Every digit produced by `decodeBaseList B h c` (`0 < B`) is strictly less than `B`. -/
theorem mem_decodeBaseList_lt {B h c v : ℕ} (hB : 0 < B) (hv : v ∈ decodeBaseList B h c) :
    v < B := by
  induction h generalizing c with
  | zero => simp [decodeBaseList] at hv
  | succ h ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Nat.mod_lt c hB
    · exact ih hv'

/-- If all digits of `xs` are `< B` (`0 < B`), then `listBaseCode B xs < B ^ xs.length`. -/
theorem listBaseCode_lt_pow {B : ℕ} (_hB : 0 < B) {xs : List ℕ} (hxs : ∀ x ∈ xs, x < B) :
    listBaseCode B xs < B ^ xs.length := by
  induction xs with
  | nil => simp [listBaseCode]
  | cons x xs ih =>
    have hx : x < B := hxs x List.mem_cons_self
    have hrec : listBaseCode B xs < B ^ xs.length :=
      ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
    simp only [listBaseCode, List.length_cons, pow_succ']
    calc x + B * listBaseCode B xs < B + B * listBaseCode B xs := Nat.add_lt_add_right hx _
      _ = B * (listBaseCode B xs + 1) := by ring
      _ ≤ B * B ^ xs.length := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hrec)

/-- `decodeBaseList` is a left inverse to `listBaseCode` on lists of digits `< B`. -/
theorem decodeBaseList_listBaseCode {B : ℕ} (hB : 0 < B) {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x < B) :
    decodeBaseList B xs.length (listBaseCode B xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < B := hxs x List.mem_cons_self
    simp only [List.length_cons, listBaseCode, decodeBaseList]
    have hmod : (x + B * listBaseCode B xs) % B = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (x + B * listBaseCode B xs) / B = listBaseCode B xs := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, zero_add]
    rw [hmod, hdiv, ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)]

/-- `listBaseCode` is a left inverse to `decodeBaseList` on `[0, B ^ h)`. -/
theorem listBaseCode_decodeBaseList {B h c : ℕ} (hB : 0 < B) (hc : c < B ^ h) :
    listBaseCode B (decodeBaseList B h c) = c := by
  induction h generalizing c with
  | zero =>
    simp only [pow_zero] at hc
    have : c = 0 := by omega
    subst this; rfl
  | succ h ih =>
    have hdiv_lt : c / B < B ^ h := by
      rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      exact hc
    simp only [decodeBaseList, listBaseCode, ih hdiv_lt]
    rw [Nat.add_comm]
    exact Nat.div_add_mod c B

/-- `listBaseCode B` is injective on lists of equal length with digits `< B`. -/
theorem listBaseCode_inj {B : ℕ} (hB : 0 < B) {xs₁ xs₂ : List ℕ}
    (hlen : xs₁.length = xs₂.length)
    (h₁ : ∀ x ∈ xs₁, x < B) (h₂ : ∀ x ∈ xs₂, x < B)
    (heq : listBaseCode B xs₁ = listBaseCode B xs₂) : xs₁ = xs₂ := by
  rw [← decodeBaseList_listBaseCode hB h₁, ← decodeBaseList_listBaseCode hB h₂, hlen, heq]

/-- Strictly increasing list of vertex indices `< N` of a finite subset `e : Finset (Fin N)`. -/
@[expose] def edgeSortedList {N : ℕ} (e : Finset (Fin N)) : List ℕ :=
  (e.image Fin.val).sort (· ≤ ·)

/-- Expansion of `edgeSortedList e` as the sorted image of `e` under `Fin.val`. -/
theorem edgeSortedList_eq_sort {N : ℕ} (e : Finset (Fin N)) :
    edgeSortedList e = (e.image Fin.val).sort (· ≤ ·) := rfl

/-- Membership characterization `x ∈ edgeSortedList e ↔ ∃ v ∈ e, v.val = x`. -/
theorem mem_edgeSortedList {N : ℕ} (e : Finset (Fin N)) {x : ℕ} :
    x ∈ edgeSortedList e ↔ ∃ v ∈ e, v.val = x := by
  rw [edgeSortedList, Finset.mem_sort, Finset.mem_image]

/-- `edgeSortedList e` has length `e.card`. -/
@[simp] theorem length_edgeSortedList {N : ℕ} (e : Finset (Fin N)) :
    (edgeSortedList e).length = e.card := by
  rw [edgeSortedList, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective]

/-- Every element of `edgeSortedList e` is `< N`. -/
theorem mem_edgeSortedList_lt {N : ℕ} (e : Finset (Fin N)) {x : ℕ} (hx : x ∈ edgeSortedList e) :
    x < N := by
  rw [edgeSortedList, Finset.mem_sort] at hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  exact v.isLt

/-- `edgeSortedList e` is strictly increasing. -/
theorem pairwise_lt_edgeSortedList {N : ℕ} (e : Finset (Fin N)) :
    (edgeSortedList e).Pairwise (· < ·) := by
  unfold edgeSortedList
  have hle := Finset.pairwise_sort (e.image Fin.val) (· ≤ ·)
  have hnd := Finset.sort_nodup (e.image Fin.val) (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) fun hEq ↦
      Nat.ne_of_lt hij (congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq))

/-- `edgeSortedList` is injective on `Finset (Fin N)`. -/
theorem edgeSortedList_inj {N : ℕ} {e₁ e₂ : Finset (Fin N)}
    (h : edgeSortedList e₁ = edgeSortedList e₂) : e₁ = e₂ := by
  have himg : e₁.image Fin.val = e₂.image Fin.val := by
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·))]
    exact iff_of_eq (congrArg (x ∈ ·) h)
  ext v
  have hv : v.val ∈ e₁.image Fin.val ↔ v.val ∈ e₂.image Fin.val := by rw [himg]
  simp only [Finset.mem_image] at hv
  exact ⟨fun h1 ↦ by obtain ⟨a, ha, heq⟩ := hv.mp ⟨v, h1, rfl⟩; exact (Fin.ext heq) ▸ ha,
    fun h2 ↦ by obtain ⟨a, ha, heq⟩ := hv.mpr ⟨v, h2, rfl⟩; exact (Fin.ext heq) ▸ ha⟩

/-- Canonical Word-RAM encoding `[N, |E(H)|, v_{0,0}, ..., v_{m-1,h-1}]` of an `h`-uniform
hypergraph `H` on `Fin N`, sorting each edge in strictly increasing vertex order and sorting edges
by ascending `listBaseCode N`. -/
@[expose] def encodeUniformHypergraph {h : ℕ} (N : ℕ) (H : TauCeti.UniformHypergraph h (Fin N)) :
    List ℕ :=
  let codes := (H.edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤ ·)
  [N, H.edges.card] ++ codes.flatMap (decodeBaseList N h)

/-- Header-plus-payload expansion of `encodeUniformHypergraph N H`. -/
theorem encodeUniformHypergraph_eq {h : ℕ} (N : ℕ) (H : TauCeti.UniformHypergraph h (Fin N)) :
    encodeUniformHypergraph N H =
      [N, H.edges.card] ++
        ((H.edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤ ·)).flatMap
          (decodeBaseList N h) := rfl

/-- Initial memory word `1` of `encodeUniformHypergraph N H` stores the vertex count `N`. -/
theorem init_mem_encodeUniformHypergraph_one {h R : ℕ} (N : ℕ)
    (H : TauCeti.UniformHypergraph h (Fin N)) :
    (Data.init (encodeUniformHypergraph N H) : Data R).mem 1 = N := rfl

/-- Initial memory word `2` of `encodeUniformHypergraph N H` stores `H.edges.card`. -/
theorem init_mem_encodeUniformHypergraph_two {h R : ℕ} (N : ℕ)
    (H : TauCeti.UniformHypergraph h (Fin N)) :
    (Data.init (encodeUniformHypergraph N H) : Data R).mem 2 = H.edges.card := rfl

/-- An empty `h`-uniform hypergraph encodes to `[N, 0]`. -/
theorem encodeUniformHypergraph_empty {h : ℕ} (N : ℕ)
    (H : TauCeti.UniformHypergraph h (Fin N)) (he : H.edges = ∅) :
    encodeUniformHypergraph N H = [N, 0] := by
  simp [encodeUniformHypergraph, he]

/-- For `1 ≤ h`, `(H.edges.image (listBaseCode N ∘ edgeSortedList)).card = H.edges.card`. -/
theorem card_image_edgeCode {h : ℕ} (hh : 1 ≤ h) (N : ℕ)
    (H : TauCeti.UniformHypergraph h (Fin N)) :
    (H.edges.image fun e ↦ listBaseCode N (edgeSortedList e)).card = H.edges.card := by
  by_cases hN : N = 0
  · subst hN
    have hemp : H.edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hc := H.edge_card e he
      have : e = ∅ := Finset.eq_empty_of_forall_notMem fun v _ ↦ Fin.elim0 v
      rw [this, Finset.card_empty] at hc
      omega
    simp [hemp]
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ edgeSortedList_inj ?_
    refine listBaseCode_inj hN_pos ?_ (fun _ hx ↦ mem_edgeSortedList_lt e₁ hx)
      (fun _ hx ↦ mem_edgeSortedList_lt e₂ hx) hEq
    rw [length_edgeSortedList, length_edgeSortedList, H.edge_card e₁ he₁, H.edge_card e₂ he₂]

/-- Exact word length `2 + h * H.edges.card` of `encodeUniformHypergraph N H` (`1 ≤ h`). -/
theorem length_encodeUniformHypergraph {h : ℕ} (hh : 1 ≤ h) (N : ℕ)
    (H : TauCeti.UniformHypergraph h (Fin N)) :
    (encodeUniformHypergraph N H).length = 2 + h * H.edges.card := by
  simp only [encodeUniformHypergraph, List.length_append, List.length_cons, List.length_nil]
  rw [List.length_flatMap]
  simp only [length_decodeBaseList, List.map_const', Finset.length_sort,
    card_image_edgeCode hh N H, List.sum_replicate, smul_eq_mul]
  ring

/-- Every `h`-uniform hypergraph on `Fin N` has `H.edges.card ≤ N.choose h`. -/
theorem card_edges_le_choose {h N : ℕ} (H : TauCeti.UniformHypergraph h (Fin N)) :
    H.edges.card ≤ N.choose h := by
  have hsub : H.edges ⊆ Finset.univ.powersetCard h := fun e he ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, H.edge_card e he⟩
  calc H.edges.card ≤ (Finset.univ.powersetCard h : Finset (Finset (Fin N))).card :=
        Finset.card_le_card hsub
    _ = N.choose h := by simp

private lemma nat_choose_le_pow : ∀ N h : ℕ, N.choose h ≤ N ^ h
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ]
    calc n.choose k + n.choose (k + 1)
        ≤ n ^ k + n ^ (k + 1) :=
          Nat.add_le_add (nat_choose_le_pow n k) (nat_choose_le_pow n (k + 1))
      _ = n ^ k * (n + 1) := by rw [pow_succ]; ring
      _ ≤ (n + 1) ^ k * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) k)
      _ = (n + 1) ^ (k + 1) := (pow_succ (n + 1) k).symm

/-- Every `h`-uniform hypergraph on `Fin N` has at most `N ^ h` hyperedges. -/
theorem card_edges_le_pow {h N : ℕ} (H : TauCeti.UniformHypergraph h (Fin N)) :
    H.edges.card ≤ N ^ h :=
  (card_edges_le_choose H).trans (nat_choose_le_pow N h)

/-- Admissibility certificate: `encodeUniformHypergraph N H` fits in `logWidth (h + 2) (N + 2)`. -/
theorem inputFits_encodeUniformHypergraph {h : ℕ} (hh : 1 ≤ h) (N : ℕ)
    (H : TauCeti.UniformHypergraph h (Fin N)) :
    InputFits (logWidth (h + 2) (N + 2)) (encodeUniformHypergraph N H) := by
  have hbase_ge3 : 3 ≤ N + 3 := by omega
  have hpow2_ge9 : 9 ≤ (N + 3) ^ (h + 2) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left hbase_ge3 2
      _ ≤ (N + 3) ^ (h + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fits_of_lt_pow ?_, fun v hv ↦ fits_of_lt_pow ?_⟩
  · change (encodeUniformHypergraph N H).length < (N + 3) ^ (h + 2)
    rw [length_encodeUniformHypergraph hh N H]
    by_cases hNh : N < h
    · have h0 : H.edges.card = 0 := by
        have := card_edges_le_choose H
        rw [Nat.choose_eq_zero_of_lt hNh] at this
        omega
      rw [h0, mul_zero]; omega
    · have hh_le : h ≤ N := Nat.le_of_not_lt hNh
      have hm := card_edges_le_pow H
      have hN_pow : N ^ h ≤ (N + 3) ^ h := Nat.pow_le_pow_left (by omega) h
      calc 2 + h * H.edges.card ≤ 2 + N * N ^ h :=
            Nat.add_le_add_left (Nat.mul_le_mul hh_le hm) 2
        _ ≤ 2 + N * (N + 3) ^ h :=
            Nat.add_le_add_left (Nat.mul_le_mul_left N hN_pow) 2
        _ ≤ 2 * (N + 3) ^ h + N * (N + 3) ^ h := by
            have : 1 ≤ (N + 3) ^ h := Nat.one_le_pow h (N + 3) (by omega)
            omega
        _ = (N + 2) * (N + 3) ^ h := by ring
        _ < (N + 3) ^ 2 * (N + 3) ^ h :=
            Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pow_pos (by omega))
        _ = (N + 3) ^ (h + 2) := by ring
  · change v < (N + 3) ^ (h + 2)
    simp only [encodeUniformHypergraph, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_flatMap, Finset.mem_sort, Finset.mem_image] at hv
    have hpow1_le : N + 3 ≤ (N + 3) ^ (h + 2) := by
      calc N + 3 = (N + 3) ^ 1 := (pow_one _).symm
        _ ≤ (N + 3) ^ (h + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    rcases hv with (rfl | rfl) | ⟨c, ⟨e, he, rfl⟩, hv_dec⟩
    · omega
    · by_cases hNh : N < h
      · have h0 : H.edges.card = 0 := by
          have := card_edges_le_choose H
          rw [Nat.choose_eq_zero_of_lt hNh] at this
          omega
        omega
      · have hm := card_edges_le_pow H
        have hN_pow : N ^ h < (N + 3) ^ (h + 2) := by
          calc N ^ h ≤ (N + 3) ^ h := Nat.pow_le_pow_left (by omega) h
            _ = 1 * (N + 3) ^ h := (one_mul _).symm
            _ < (N + 3) ^ 2 * (N + 3) ^ h :=
                Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pow_pos (by omega))
            _ = (N + 3) ^ (h + 2) := by ring
        omega
    · have hN_pos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
        subst hN0
        have hc := H.edge_card e he
        have : e = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
        rw [this, Finset.card_empty] at hc
        omega
      have hv_lt : v < N := mem_decodeBaseList_lt hN_pos hv_dec
      omega

/-- Lexicographic vertex equivalence `(i, v) ↦ i * n + v` between `Fin k × Fin n` and
`Fin (k * n)`. -/
@[expose] def partiteVertexEquiv (k n : ℕ) : Fin k × Fin n ≃ Fin (k * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    calc p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * n := by ring
      _ ≤ k * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt p.1.isLt)⟩
  invFun u :=
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, Nat.mul_zero] at u
      exact Fin.elim0 u
    (⟨u.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm k n))⟩,
     ⟨u.val % n, Nat.mod_lt u.val hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      rcases p with ⟨_, v⟩
      rw [h0] at v
      exact Fin.elim0 v
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv u := by
    ext
    dsimp only
    rw [Nat.mul_comm _ n]
    exact Nat.div_add_mod u.val n

/-- Numeric value `(partiteVertexEquiv k n p).val = p.1.val * n + p.2.val`. -/
@[simp] theorem partiteVertexEquiv_apply_val (k n : ℕ) (p : Fin k × Fin n) :
    (partiteVertexEquiv k n p).val = p.1.val * n + p.2.val := rfl

/-- Push a balanced `k`-partite `h`-uniform hypergraph on `Fin k × Fin n` forward along
`partiteVertexEquiv k n` to an `h`-uniform hypergraph on `Fin (k * n)`. -/
@[expose, simps] def toFinUniform {h k n : ℕ} (G : PartiteHypergraph h k (Fin n)) :
    TauCeti.UniformHypergraph h (Fin (k * n)) where
  edges := G.edges.image fun e ↦ e.map (partiteVertexEquiv k n).toEmbedding
  edge_card _ he := by
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_map]
    exact G.edge_card e heG

/-- `toFinUniform G` has the exact same number of hyperedges as `G`. -/
theorem card_edges_toFinUniform {h k n : ℕ}
    (G : PartiteHypergraph h k (Fin n)) :
    (toFinUniform G).edges.card = G.edges.card := by
  refine Finset.card_image_of_injective _ fun e₁ e₂ hEq ↦ ?_
  ext p
  have hmem := congrArg (partiteVertexEquiv k n p ∈ ·) hEq
  simpa using hmem

/-- `toFinUniform G` contains an `m`-clique if and only if `G.toUniformHypergraph` does. -/
theorem hasClique_toFinUniform_iff {h k n : ℕ}
    (G : PartiteHypergraph h k (Fin n)) (m : ℕ) :
    UniformHypergraph.HasClique (toFinUniform G) m ↔
      UniformHypergraph.HasClique G.toUniformHypergraph m := by
  let emb := (partiteVertexEquiv k n).toEmbedding
  let symEmb := (partiteVertexEquiv k n).symm.toEmbedding
  have hleft : ∀ p, symEmb (emb p) = p := fun p ↦ by simp [emb, symEmb]
  have hright : ∀ u, emb (symEmb u) = u := fun u ↦ by simp [emb, symEmb]
  constructor
  · rintro ⟨S', hcard', hclq'⟩
    refine ⟨S'.map symEmb, by rw [Finset.card_map]; exact hcard', fun e heS heh ↦ ?_⟩
    have hmap_sub : e.map emb ⊆ S' := fun u hu ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨u', hu', hEq⟩ := Finset.mem_map.mp (heS hp)
      rw [← hEq, hright]; exact hu'
    have hmem := hclq' (e.map emb) hmap_sub (by rw [Finset.card_map]; exact heh)
    obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp hmem
    have : e₀ = e := by
      ext p
      have hm := congrArg (emb p ∈ ·) hEq
      simpa [emb] using hm
    exact this ▸ he₀
  · rintro ⟨S, hcard, hclq⟩
    refine ⟨S.map emb, by rw [Finset.card_map]; exact hcard, fun e' he'S he'h ↦ ?_⟩
    have hmap_sub : e'.map symEmb ⊆ S := fun p hp ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp (he'S hu)
      rw [← hEq, hleft]; exact hp'
    have heG := hclq (e'.map symEmb) hmap_sub (by rw [Finset.card_map]; exact he'h)
    refine Finset.mem_image.mpr ⟨e'.map symEmb, heG, ?_⟩
    ext u
    simp only [Finset.mem_map]
    exact ⟨fun ⟨p, ⟨u', hu', hEq⟩, hpEq⟩ ↦ by
        change emb p = u at hpEq
        rw [← hpEq, ← hEq, hright]; exact hu',
      fun hu ↦ ⟨symEmb u, ⟨u, hu, rfl⟩, hright u⟩⟩

/-- `toFinUniform G` has the exact same `m`-clique count as `G.toUniformHypergraph`. -/
theorem cliqueCount_toFinUniform {h k n : ℕ}
    (G : PartiteHypergraph h k (Fin n)) (m : ℕ) :
    UniformHypergraph.cliqueCount (toFinUniform G) m =
      UniformHypergraph.cliqueCount G.toUniformHypergraph m := by
  classical
  rw [UniformHypergraph.cliqueCount_eq_card_filter, UniformHypergraph.cliqueCount_eq_card_filter]
  let emb := (partiteVertexEquiv k n).toEmbedding
  let symEmb := (partiteVertexEquiv k n).symm.toEmbedding
  have hleft : ∀ p, symEmb (emb p) = p := fun p ↦ by simp [emb, symEmb]
  have hright : ∀ u, emb (symEmb u) = u := fun u ↦ by simp [emb, symEmb]
  symm
  refine Finset.card_bij (fun S _ ↦ S.map emb) ?_ ?_ ?_
  · intro S hS
    have hclq := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, ⟨by rw [Finset.card_map]; exact hclq.1, fun e' he'S he'h ↦ ?_⟩⟩
    have hsub : e'.map symEmb ⊆ S := fun p hp ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp (he'S hu)
      rw [← hEq, hleft]; exact hp'
    refine Finset.mem_image.mpr ⟨e'.map symEmb,
      hclq.2 _ hsub (by rw [Finset.card_map]; exact he'h), ?_⟩
    ext u
    simp only [Finset.mem_map]
    exact ⟨fun ⟨p, ⟨u', hu', hEq⟩, hpEq⟩ ↦ by
        change emb p = u at hpEq
        rw [← hpEq, ← hEq, hright]; exact hu',
      fun hu ↦ ⟨symEmb u, ⟨u, hu, rfl⟩, hright u⟩⟩
  · intro S₁ _ S₂ _ hEq
    ext p
    have hm := congrArg (emb p ∈ ·) hEq
    simpa [emb] using hm
  · intro S' hS'
    have hclq' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS').2
    refine ⟨S'.map symEmb, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, ⟨by rw [Finset.card_map]; exact hclq'.1, fun e heS heh ↦ ?_⟩⟩, ?_⟩
    · have hsub : e.map emb ⊆ S' := fun u hu ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨u', hu', hEq⟩ := Finset.mem_map.mp (heS hp)
        rw [← hEq, hright]; exact hu'
      obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_image.mp
        (hclq'.2 _ hsub (by rw [Finset.card_map]; exact heh))
      have : e₀ = e := by ext p; simpa [emb] using congrArg (emb p ∈ ·) hEq
      exact this ▸ he₀
    · ext u
      simp only [Finset.mem_map]
      exact ⟨fun ⟨p, ⟨u', hu', hEq⟩, hpEq⟩ ↦ by
          rw [← hpEq, ← hEq, hright]; exact hu',
        fun hu ↦ ⟨symEmb u, ⟨u, hu, rfl⟩, hright u⟩⟩

/-- Canonical Word-RAM encoding of a balanced `k`-partite `h`-uniform hypergraph `G` on
`Fin k × Fin n`, defined directly as `encodeUniformHypergraph (k * n) (toFinUniform G)`. -/
@[expose] def encodePartiteHypergraph {h k : ℕ} (n : ℕ) (G : PartiteHypergraph h k (Fin n)) :
    List ℕ :=
  encodeUniformHypergraph (k * n) (toFinUniform G)

/-- Expansion of `encodePartiteHypergraph n G` via `encodeUniformHypergraph` and `toFinUniform`.
-/
theorem encodePartiteHypergraph_eq {h k : ℕ} (n : ℕ) (G : PartiteHypergraph h k (Fin n)) :
    encodePartiteHypergraph n G = encodeUniformHypergraph (k * n) (toFinUniform G) := rfl

/-- Initial memory word `1` of `encodePartiteHypergraph n G` stores `k * n`. -/
theorem init_mem_encodePartiteHypergraph_one {h k R : ℕ} (n : ℕ)
    (G : PartiteHypergraph h k (Fin n)) :
    (Data.init (encodePartiteHypergraph n G) : Data R).mem 1 = k * n := rfl

/-- Initial memory word `2` of `encodePartiteHypergraph n G` stores `G.edges.card`. -/
theorem init_mem_encodePartiteHypergraph_two {h k R : ℕ} (n : ℕ)
    (G : PartiteHypergraph h k (Fin n)) :
    (Data.init (encodePartiteHypergraph n G) : Data R).mem 2 = G.edges.card := by
  exact (init_mem_encodeUniformHypergraph_two (k * n) (toFinUniform G)).trans
    (card_edges_toFinUniform G)

/-- Convert a simple graph on `Fin N` into its `2`-uniform hypergraph on `Fin N`. -/
@[expose] def simpleGraphToUniform2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    TauCeti.UniformHypergraph 2 (Fin N) where
  edges := (Finset.univ.powersetCard 2).filter fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- A pair `{u, v}` (`u ≠ v`) is an edge of `simpleGraphToUniform2 G` iff `G.Adj u v`. -/
theorem mem_simpleGraphToUniform2_pair {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {u v : Fin N} (huv : u ≠ v) :
    ({u, v} : Finset (Fin N)) ∈ (simpleGraphToUniform2 G).edges ↔ G.Adj u v := by
  simp only [simpleGraphToUniform2, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, Finset.card_pair huv, and_self, true_and]
  refine ⟨fun h ↦ h u (by simp) v (by simp) huv, fun hadj a ha b hb hab ↦ ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact absurd rfl hab
  · rw [Finset.mem_singleton.mp hb']; exact hadj
  · rw [Finset.mem_singleton.mp ha']; exact hadj.symm
  · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
    exact absurd rfl hab

/-- Canonical Word-RAM encoding of a simple graph `G` on `Fin N`. -/
@[expose] def encodeSimpleGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : List ℕ :=
  encodeUniformHypergraph N (simpleGraphToUniform2 G)

/-- Expansion of `encodeSimpleGraph G` via `simpleGraphToUniform2 G`. -/
theorem encodeSimpleGraph_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    encodeSimpleGraph G = encodeUniformHypergraph N (simpleGraphToUniform2 G) := rfl

/-! ### 2. Fine-Grained Hyperclique Hypotheses (`article.tex:237–243`) -/

/-- Target exponent of `$h$-Uniform $k$-Hyperclique`: `(ω * k) / 3` for `h = 2` and `k` for
`h ≠ 2` (`h ≥ 3`). -/
@[expose] noncomputable def hypercliqueTargetExp (h k : ℕ) : ℝ :=
  if h = 2 then matMulOmega * (k : ℝ) / 3 else (k : ℝ)

/-- Target exponent for graphs (`h = 2`): `matMulOmega * k / 3`. -/
@[simp] theorem hypercliqueTargetExp_two (k : ℕ) :
    hypercliqueTargetExp 2 k = matMulOmega * (k : ℝ) / 3 := by
  simp [hypercliqueTargetExp]

/-- Target exponent for uniform hypergraphs (`h ≠ 2`): `k`. -/
theorem hypercliqueTargetExp_of_ne_two {h : ℕ} (hh : h ≠ 2) (k : ℕ) :
    hypercliqueTargetExp h k = (k : ℝ) := by
  simp [hypercliqueTargetExp, hh]

/-- Balanced `k`-partite `h`-uniform `k`-clique detection on `Cslib.WordRAM` (`Basis.standard`) at
rate exponent `γ`. -/
@[expose] def PartiteHypercliqueAtRate (h k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : (Σ n : ℕ, PartiteHypergraph h k (Fin n)) → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.DecidesInTime (fun _ x ↦ encodePartiteHypergraph x.1 x.2)
      {x | x.2.HasPartiteClique} time
      (fun x w ↦ logWidth kW (k * x.1 + 3) ≤ w) ∧
    ∀ (x : Σ n : ℕ, PartiteHypergraph h k (Fin n)) (w : ℕ),
      1 ≤ x.1 → logWidth kW (k * x.1 + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.1 : ℝ) ^ γ

/-- Bundled regular balanced `k`-partite `h`-uniform hypergraph instance `(n, lam, G, hReg)`. -/
structure RegularPartiteHypercliqueInstance (h k : ℕ) where
  /-- Per-part vertex count `n`. -/
  n : ℕ
  /-- Codegree parameter `lam`. -/
  lam : ℕ
  /-- Underlying `k`-partite `h`-uniform hypergraph. -/
  graph : PartiteHypergraph h k (Fin n)
  /-- `(h - 1, lam)`-regularity proof. -/
  isRegular : graph.IsRegular lam

/-- Regular `k`-partite `h`-uniform `k`-clique detection on `Cslib.WordRAM` (`Basis.standard`) at
rate exponent `γ`. -/
@[expose] def RegularPartiteHypercliqueAtRate (h k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : RegularPartiteHypercliqueInstance h k → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.DecidesInTime (fun _ x ↦ encodePartiteHypergraph x.n x.graph)
      {x | x.graph.HasPartiteClique} time
      (fun x w ↦ logWidth kW (k * x.n + 3) ≤ w) ∧
    ∀ (x : RegularPartiteHypercliqueInstance h k) (w : ℕ),
      1 ≤ x.n → logWidth kW (k * x.n + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.n : ℝ) ^ γ

/-- General (unpartite) `h`-uniform `k`-clique detection on `Cslib.WordRAM` (`Basis.standard`) at
rate exponent `γ`. -/
@[expose] def GeneralHypercliqueAtRate (h k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : (Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.DecidesInTime (fun _ x ↦ encodeUniformHypergraph x.1 x.2)
      {x | UniformHypergraph.HasClique x.2 k} time
      (fun x w ↦ logWidth kW (x.1 + 3) ≤ w) ∧
    ∀ (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w : ℕ),
      1 ≤ x.1 → logWidth kW (x.1 + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.1 : ℝ) ^ γ

/-- Open conjecture (`article.tex:237–243`, Lincoln–Vassilevska Williams–Williams 2018): the
`$h$-Uniform $k$-Hyperclique Hypothesis` on `k`-partite `h`-uniform hypergraphs (`k > h`,
`h ≥ 2`). -/
@[expose] def PartiteHypercliqueConjecture (h k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ PartiteHypercliqueAtRate h k (hypercliqueTargetExp h k - ε)

/-- Open conjecture: the regular `k`-partite `$h$-Uniform $k$-Hyperclique Hypothesis`. -/
@[expose] def RegularPartiteHypercliqueConjecture (h k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ RegularPartiteHypercliqueAtRate h k (hypercliqueTargetExp h k - ε)

/-- Open conjecture: the general (unpartite) `$h$-Uniform $k$-Hyperclique Hypothesis`. -/
@[expose] def GeneralHypercliqueConjecture (h k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ GeneralHypercliqueAtRate h k (hypercliqueTargetExp h k - ε)

/-- Counting `k`-cliques in general `h`-uniform hypergraphs on `Cslib.WordRAM` at rate `γ`
(`Theorem 3.15`, `article.tex:424–426`). We require `logWidth kW (x.1 + 3)` and enough bits for the
output count `x.1.choose k ≤ x.1 ^ k`, namely `logWidth (max kW (k + 2)) (x.1 + 3)`. -/
@[expose] def GeneralHypercliqueCountAtRate (h k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : (Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ x ↦ encodeUniformHypergraph x.1 x.2) time
      (fun x w ↦ logWidth kW (x.1 + 3) ≤ w)
      (fun x ↦ UniformHypergraph.cliqueCount x.2 k) ∧
    ∀ (x : Σ N : ℕ, TauCeti.UniformHypergraph h (Fin N)) (w : ℕ),
      1 ≤ x.1 → logWidth kW (x.1 + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.1 : ℝ) ^ γ

/-- Counting `k`-cliques in regular `k`-partite `h`-uniform hypergraphs on `Cslib.WordRAM` at rate
`γ` (`Theorem 3.15`, `article.tex:424–426`). -/
@[expose] def RegularPartiteHypercliqueCountAtRate (h k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : RegularPartiteHypercliqueInstance h k → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ x ↦ encodePartiteHypergraph x.n x.graph) time
      (fun x w ↦ logWidth kW (k * x.n + 3) ≤ w)
      (fun x ↦ UniformHypergraph.cliqueCount x.graph.toUniformHypergraph k) ∧
    ∀ (x : RegularPartiteHypercliqueInstance h k) (w : ℕ),
      1 ≤ x.n → logWidth kW (k * x.n + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.n : ℝ) ^ γ

/-! ### 3. Signed Hypergraphs, Template Hypergraphs, and Signed Product (`article.tex:269–294`) -/

/-- Definition 3.3 (`article.tex:269–273`): a `k`-partite `h`-uniform signed hypergraph
`T = (T_1 ∪ ... ∪ T_k, E^+, E^-)` represented by disjoint positive and negative partite `h`-edge
sets. -/
structure SignedPartiteHypergraph (h k : ℕ) (β : Type*) where
  /-- Positive hyperedges `E^+(T)`. -/
  posEdges : Finset (Finset (Fin k × β))
  /-- Negative hyperedges `E^-(T)`. -/
  negEdges : Finset (Finset (Fin k × β))
  /-- `E^+` and `E^-` are disjoint. -/
  disjoint_edges : Disjoint posEdges negEdges
  /-- Every positive edge has cardinality `h`. -/
  pos_card : ∀ e ∈ posEdges, e.card = h
  /-- Every negative edge has cardinality `h`. -/
  neg_card : ∀ e ∈ negEdges, e.card = h
  /-- Every positive edge meets each part at most once. -/
  pos_partite : ∀ e ∈ posEdges, IsPartiteSubset e
  /-- Every negative edge meets each part at most once. -/
  neg_partite : ∀ e ∈ negEdges, IsPartiteSubset e

/-- Underlying positive `k`-partite `h`-uniform hypergraph `T^+ = (V, E^+)` (`article.tex:290`). -/
@[expose, simps] def SignedPartiteHypergraph.posHypergraph {h k : ℕ} {β : Type*}
    (T : SignedPartiteHypergraph h k β) : PartiteHypergraph h k β where
  edges := T.posEdges
  edge_card := T.pos_card
  partite := T.pos_partite

/-- Underlying negative `k`-partite `h`-uniform hypergraph `T^- = (V, E^-)` (`article.tex:290`). -/
@[expose, simps] def SignedPartiteHypergraph.negHypergraph {h k : ℕ} {β : Type*}
    (T : SignedPartiteHypergraph h k β) : PartiteHypergraph h k β where
  edges := T.negEdges
  edge_card := T.neg_card
  partite := T.neg_partite

/-- Full unsigned `k`-partite `h`-uniform hypergraph `(V, E^+ ∪ E^-)` of a signed hypergraph `T`. -/
@[expose, simps] def SignedPartiteHypergraph.unionHypergraph {h k : ℕ} {β : Type*} [DecidableEq β]
    (T : SignedPartiteHypergraph h k β) : PartiteHypergraph h k β where
  edges := T.posEdges ∪ T.negEdges
  edge_card e he := (Finset.mem_union.mp he).elim (T.pos_card e) (T.neg_card e)
  partite e he := (Finset.mem_union.mp he).elim (T.pos_partite e) (T.neg_partite e)

/-- Definition 3.5 (`article.tex:287–294`): `T` is an `(h, k)`-template hypergraph if:
1. there exists `lam > 0` such that both `T^+` and `T^-` are `(h - 1, lam)`-regular;
2. `T^+` contains a `k`-clique;
3. no `(h + 1)`-clique of `T` (`T.unionHypergraph`) contains any negative edge from `E^-`. -/
@[expose] def SignedPartiteHypergraph.IsTemplate {h k : ℕ} {β : Type*} [DecidableEq β]
    (T : SignedPartiteHypergraph h k β) : Prop :=
  (∃ lam : ℕ, 0 < lam ∧ T.posHypergraph.IsRegular lam ∧ T.negHypergraph.IsRegular lam) ∧
  UniformHypergraph.HasClique T.posHypergraph.toUniformHypergraph k ∧
  ∀ S : Finset (Fin k × β),
    UniformHypergraph.IsNClique T.unionHypergraph.toUniformHypergraph (h + 1) S →
    ∀ e ⊆ S, e ∉ T.negEdges

/-- Definition 3.4 (`article.tex:276–284`): the signed product `G ⊗_± T` of an `h`-uniform
hypergraph `G = (V, E)` and a `k`-partite `h`-uniform signed hypergraph `T`, producing a balanced
`k`-partite `h`-uniform hypergraph on `Fin k × (V × β)`:
- for `{t_1, ..., t_h} ∈ E^+` and `u_1, ..., u_h ∈ V` forming an edge of `G`,
  `{(t_1.1, (u_1, t_1.2)), ..., (t_h.1, (u_h, t_h.2))} ∈ E(G')`;
- for `{t_1, ..., t_h} ∈ E^-` and not-necessarily-distinct `u_1, ..., u_h ∈ V` forming a non-edge
  of `G` (`{u_1, ..., u_h} ∉ E(G)`), `{(t_1.1, (u_1, t_1.2)), ..., (t_h.1, (u_h, t_h.2))} ∈ E(G')`.
-/
@[expose] def signedProduct {h k : ℕ} {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] [DecidableEq β] (G : TauCeti.UniformHypergraph h V)
    (T : SignedPartiteHypergraph h k β) : PartiteHypergraph h k (V × β) where
  edges := (Finset.univ.powersetCard h).filter fun e ↦
    IsPartiteSubset e ∧
      ((e.image (fun p ↦ (p.1, p.2.2)) ∈ T.posEdges ∧ e.image (fun p ↦ p.2.1) ∈ G.edges) ∨
       (e.image (fun p ↦ (p.1, p.2.2)) ∈ T.negEdges ∧ e.image (fun p ↦ p.2.1) ∉ G.edges))
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  partite _ he := (Finset.mem_filter.mp he).2.1

/-- Membership characterization for `(signedProduct G T).edges`. -/
theorem mem_signedProduct_edges_iff {h k : ℕ} {V β : Type*} [Fintype V] [DecidableEq V]
    [Fintype β] [DecidableEq β] {G : TauCeti.UniformHypergraph h V}
    {T : SignedPartiteHypergraph h k β} {e : Finset (Fin k × (V × β))} :
    e ∈ (signedProduct G T).edges ↔
      e.card = h ∧ IsPartiteSubset e ∧
        ((e.image (fun p ↦ (p.1, p.2.2)) ∈ T.posEdges ∧ e.image (fun p ↦ p.2.1) ∈ G.edges) ∨
         (e.image (fun p ↦ (p.1, p.2.2)) ∈ T.negEdges ∧ e.image (fun p ↦ p.2.1) ∉ G.edges)) := by
  simp only [signedProduct, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]

/-! ### 4. Boolean CSPs, Characteristic Polynomials, Symmetrization, and §1.2 Predicates -/

/-- A Boolean constraint predicate of fixed arity `r` (`φ : (Fin r → Bool) → Bool`). -/
structure ConstraintPred where
  /-- Arity `r` of the Boolean constraint predicate. -/
  arity : ℕ
  /-- Truth table `φ : {0, 1}^r → {0, 1}`. -/
  pred : (Fin arity → Bool) → Bool

/-- Logical negation `!φ` of a `ConstraintPred`. -/
@[expose, simps] def ConstraintPred.neg (φ : ConstraintPred) : ConstraintPred where
  arity := φ.arity
  pred x := !φ.pred x

/-- A finite Boolean constraint family `F` (`article.tex:453`). -/
abbrev ConstraintFamily := List ConstraintPred

/-- Elementwise negated constraint family `{!φ | φ ∈ F}` for `maxCSP_k ↔ minCSP_k` duality
(`article.tex:484`). -/
@[expose] def negConstraintFamily (F : ConstraintFamily) : ConstraintFamily :=
  F.map ConstraintPred.neg

/-- Characteristic degree `deg(F) = max_{φ ∈ F} charDeg(φ)` of a finite Boolean constraint family
(`article.tex:462`). -/
@[expose] noncomputable def familyDegree (F : ConstraintFamily) : ℕ :=
  (F.map fun φ ↦ charDeg φ.pred).foldr max 0

/-- The empty constraint family has degree `0`. -/
@[simp] theorem familyDegree_nil : familyDegree [] = 0 := rfl

/-- Recursive characterization of `familyDegree (φ :: F)`. -/
@[simp] theorem familyDegree_cons (φ : ConstraintPred) (F : ConstraintFamily) :
    familyDegree (φ :: F) = max (charDeg φ.pred) (familyDegree F) := rfl

/-- Maximum arity `max_{φ ∈ F} φ.arity` of a finite Boolean constraint family. -/
@[expose] def familyMaxArity (F : ConstraintFamily) : ℕ :=
  (F.map ConstraintPred.arity).foldr max 0

/-- Every predicate `F[idx]` in `F` has characteristic degree at most `familyDegree F`. -/
theorem charDeg_get_le_familyDegree (F : ConstraintFamily) (idx : Fin F.length) :
    charDeg (F[idx]).pred ≤ familyDegree F := by
  induction F with
  | nil => exact Fin.elim0 idx
  | cons hd tl ih =>
    dsimp only [familyDegree, List.map_cons, List.foldr_cons]
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_right (ih idx')

/-- Every predicate `F[idx]` in `F` has arity at most `familyMaxArity F`. -/
theorem arity_get_le_familyMaxArity (F : ConstraintFamily) (idx : Fin F.length) :
    (F[idx]).arity ≤ familyMaxArity F := by
  induction F with
  | nil => exact Fin.elim0 idx
  | cons hd tl ih =>
    dsimp only [familyMaxArity, List.map_cons, List.foldr_cons]
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_right (ih idx')

/-- Whenever `0 < familyDegree F`, some `idx : Fin F.length` achieves
`charDeg (F[idx]).pred = familyDegree F`. -/
theorem exists_charDeg_eq_familyDegree {F : ConstraintFamily} (hpos : 0 < familyDegree F) :
    ∃ idx : Fin F.length, charDeg (F[idx]).pred = familyDegree F := by
  induction F with
  | nil => simp [familyDegree] at hpos
  | cons hd tl ih =>
    have hfold : familyDegree (hd :: tl) = max (charDeg hd.pred) (familyDegree tl) := rfl
    rw [hfold] at hpos ⊢
    by_cases hge : familyDegree tl ≤ charDeg hd.pred
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
      rw [Nat.max_eq_left hge]
      rfl
    · have hlt : charDeg hd.pred < familyDegree tl := Nat.lt_of_not_ge hge
      have htl_pos : 0 < familyDegree tl := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      obtain ⟨idx', hidx'⟩ := ih htl_pos
      refine ⟨idx'.succ, ?_⟩
      rw [Nat.max_eq_right (Nat.le_of_lt hlt)]
      exact hidx'

/-- Negating every predicate in `F` preserves `familyDegree` (`charDeg (!φ) = charDeg φ`). -/
@[simp] theorem familyDegree_negConstraintFamily (F : ConstraintFamily) :
    familyDegree (negConstraintFamily F) = familyDegree F := by
  unfold familyDegree negConstraintFamily
  rw [List.map_map]
  have hfun : ((fun φ : ConstraintPred ↦ charDeg φ.pred) ∘ ConstraintPred.neg) =
      fun φ : ConstraintPred ↦ charDeg φ.pred := by
    funext φ
    exact charDeg_not φ.pred
  rw [hfun]

/-- A single constraint `φ_i(x_{i_1}, ..., x_{i_r})` over `n` Boolean variables (`Fin n`) from `F`
(`article.tex:454–456, 487`). -/
structure CSPConstraint (F : ConstraintFamily) (n : ℕ) where
  /-- Index selecting `F[predIdx]` from `F`. -/
  predIdx : Fin F.length
  /-- Variable selection `Fin (F[predIdx].arity) → Fin n`. -/
  vars : Fin (F[predIdx].arity) → Fin n

/-- An instance `Φ` of `maxCSP_k(F)` / `minCSP_k(F)` over `n` variables (`article.tex:452–457`). -/
structure CSPInstance (F : ConstraintFamily) where
  /-- Number of Boolean variables `n`. -/
  n : ℕ
  /-- List of `m` constraints over `Fin n`. -/
  constraints : List (CSPConstraint F n)

/-- An instance is duplicate-free if every constraint applies its predicate to pairwise distinct
variables and no two constraints apply the same predicate to the same variable tuple. -/
def CSPInstance.IsDuplicateFree {F : ConstraintFamily} (Φ : CSPInstance F) : Prop :=
  (∀ c ∈ Φ.constraints, Function.Injective c.vars) ∧
  List.Pairwise (fun c₁ c₂ ↦
    ¬(∃ hEq : c₁.predIdx = c₂.predIdx,
        ∀ j : Fin (F[c₁.predIdx].arity),
          c₁.vars j = c₂.vars (j.cast (congrArg (fun idx ↦ (F[idx]).arity) hEq))))
    Φ.constraints

/-- Flat Word-RAM encoding `[n, m, t_0, x_{0,0}, ..., x_{0,r_0-1}, ...]` of `CSPInstance F`. -/
@[expose] def encodeCSPInstance {F : ConstraintFamily} (Φ : CSPInstance F) : List ℕ :=
  [Φ.n, Φ.constraints.length] ++
    Φ.constraints.flatMap fun c ↦
      c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val)

/-- Header-plus-payload expansion of `encodeCSPInstance Φ`. -/
theorem encodeCSPInstance_eq {F : ConstraintFamily} (Φ : CSPInstance F) :
    encodeCSPInstance Φ =
      [Φ.n, Φ.constraints.length] ++
        Φ.constraints.flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val) := rfl

/-- Initial memory word `1` of `encodeCSPInstance Φ` stores `Φ.n`. -/
theorem init_mem_encodeCSPInstance_one {F : ConstraintFamily} {R : ℕ}
    (Φ : CSPInstance F) :
    (Data.init (encodeCSPInstance Φ) : Data R).mem 1 = Φ.n := rfl

/-- Initial memory word `2` of `encodeCSPInstance Φ` stores `Φ.constraints.length`. -/
theorem init_mem_encodeCSPInstance_two {F : ConstraintFamily} {R : ℕ}
    (Φ : CSPInstance F) :
    (Data.init (encodeCSPInstance Φ) : Data R).mem 2 = Φ.constraints.length := rfl

/-- Scale parameter `n + m + |F| + maxArity + 3` for `encodeCSPInstance`. -/
@[expose] def CSPInstance.scale {F : ConstraintFamily} (Φ : CSPInstance F) : ℕ :=
  Φ.n + Φ.constraints.length + F.length + familyMaxArity F + 3

/-- Additive expansion of `CSPInstance.scale`. -/
theorem CSPInstance.scale_eq {F : ConstraintFamily} (Φ : CSPInstance F) :
    Φ.scale = Φ.n + Φ.constraints.length + F.length + familyMaxArity F + 3 := rfl

/-- `3 ≤ Φ.scale` for every CSP instance `Φ`. -/
theorem CSPInstance.three_le_scale {F : ConstraintFamily} (Φ : CSPInstance F) :
    3 ≤ Φ.scale := by
  rw [CSPInstance.scale_eq]; omega

/-- Word-length upper bound on `encodeCSPInstance Φ`. -/
theorem length_encodeCSPInstance_le {F : ConstraintFamily} (Φ : CSPInstance F) :
    (encodeCSPInstance Φ).length ≤ 2 + (familyMaxArity F + 1) * Φ.constraints.length := by
  simp only [encodeCSPInstance, List.length_append, List.length_cons, List.length_nil]
  suffices h : (Φ.constraints.flatMap fun c ↦
      c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val)).length ≤
        (familyMaxArity F + 1) * Φ.constraints.length by omega
  induction Φ.constraints with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_ofFn]
    have har := arity_get_le_familyMaxArity F c.predIdx
    nlinarith

/-- Every word and length of `encodeCSPInstance Φ` fits in `logWidth 3 Φ.scale`. -/
theorem inputFits_encodeCSPInstance {F : ConstraintFamily} (Φ : CSPInstance F) :
    InputFits (logWidth 3 Φ.scale) (encodeCSPInstance Φ) := by
  have h1_lt_cube : Φ.scale < (Φ.scale + 1) ^ 3 := by
    calc Φ.scale < Φ.scale + 1 := Nat.lt_succ_self _
      _ = (Φ.scale + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Φ.scale + 1) ^ 3 := Nat.pow_le_pow_right (by unfold CSPInstance.scale; omega) (by decide)
  refine ⟨fits_of_lt_pow ?_, fun v hv ↦ fits_of_lt_pow ?_⟩
  · calc (encodeCSPInstance Φ).length
        ≤ 2 + (familyMaxArity F + 1) * Φ.constraints.length := length_encodeCSPInstance_le Φ
      _ ≤ 2 + Φ.scale * Φ.scale :=
          Nat.add_le_add_left (Nat.mul_le_mul (by unfold CSPInstance.scale; omega)
            (by unfold CSPInstance.scale; omega)) 2
      _ < (Φ.scale + 1) * (Φ.scale + 1) * 1 := by
          have : 3 ≤ Φ.scale := by unfold CSPInstance.scale; omega
          nlinarith
      _ ≤ (Φ.scale + 1) * (Φ.scale + 1) * (Φ.scale + 1) :=
          Nat.mul_le_mul_left _ (by unfold CSPInstance.scale; omega)
      _ = (Φ.scale + 1) ^ 3 := by ring
  · simp only [encodeCSPInstance, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_ofFn] at hv
    have hv_le : v ≤ Φ.scale := by
      unfold CSPInstance.scale
      rcases hv with (rfl | rfl) | ⟨c, _, rfl | ⟨j, rfl⟩⟩
      · omega
      · omega
      · have := c.predIdx.isLt; omega
      · have := (c.vars j).isLt; omega
    exact hv_le.trans_lt h1_lt_cube

/-- Number of constraints `Φ(a)` satisfied by a Boolean assignment `a : Fin Φ.n → Bool`
(`article.tex:488`). -/
@[expose] def CSPInstance.eval {F : ConstraintFamily} (Φ : CSPInstance F) (a : Fin Φ.n → Bool) :
    ℕ :=
  (Φ.constraints.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).length

/-- Filter-length expansion of `CSPInstance.eval`. -/
theorem CSPInstance.eval_eq_length_filter {F : ConstraintFamily} (Φ : CSPInstance F)
    (a : Fin Φ.n → Bool) :
    Φ.eval a = (Φ.constraints.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).length := rfl

/-- Sum of `boolToInt` values over `Φ.constraints` equals `(Φ.eval a : ℤ)`. -/
theorem CSPInstance.eval_cast_eq_sum {F : ConstraintFamily} (Φ : CSPInstance F)
    (a : Fin Φ.n → Bool) :
    (Φ.eval a : ℤ) =
      (Φ.constraints.map fun c ↦ boolToInt ((F[c.predIdx]).pred (a ∘ c.vars))).sum := by
  unfold CSPInstance.eval
  induction Φ.constraints with
  | nil => rfl
  | cons c cs ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases h : (F[c.predIdx]).pred (a ∘ c.vars)
    · simp only [Bool.false_eq_true, ↓reduceIte, boolToInt_false, zero_add]
      exact ih
    · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, boolToInt_true]
      omega

/-- Multivariate integer polynomial `P_Φ(x_1, ..., x_n) = ∑_{C_i ∈ Φ} f_i(x_{i_1}, ..., x_{i_r})`
associated to `Φ` (`article.tex:496–500`). -/
noncomputable def CSPInstance.poly {F : ConstraintFamily} (Φ : CSPInstance F) :
    MvPolynomial (Fin Φ.n) ℤ :=
  (Φ.constraints.map fun c ↦
    MvPolynomial.rename c.vars (charPoly (F[c.predIdx]).pred)).sum

/-- Observation 4.4 (`article.tex:490–502`): for every Boolean assignment `a : Fin Φ.n → Bool`,
`(Φ.eval a : ℤ)` equals `P_Φ(a(x_1), ..., a(x_n))`, i.e. the sum of the characteristic polynomials
of all constraints in `Φ` evaluated at `boolToInt ∘ a`. -/
theorem eval_eq_mvPolynomial_eval {F : ConstraintFamily} (Φ : CSPInstance F)
    (a : Fin Φ.n → Bool) :
    (Φ.eval a : ℤ) = MvPolynomial.eval (fun v ↦ boolToInt (a v)) Φ.poly ∧
    (Φ.eval a : ℤ) =
      (Φ.constraints.map fun c ↦
        MvPolynomial.eval (fun j ↦ boolToInt (a (c.vars j)))
          (charPoly (F[c.predIdx]).pred)).sum := by
  have hlist :
      (Φ.constraints.map fun c ↦
        MvPolynomial.eval (fun v ↦ boolToInt (a v))
          (MvPolynomial.rename c.vars (charPoly (F[c.predIdx]).pred))) =
      (Φ.constraints.map fun c ↦ boolToInt ((F[c.predIdx]).pred (a ∘ c.vars))) := by
    refine List.map_congr_left fun c _ ↦ ?_
    rw [MvPolynomial.eval_rename]
    exact eval_charPoly (F[c.predIdx]).pred (a ∘ c.vars)
  have hlist2 :
      (Φ.constraints.map fun c ↦
        MvPolynomial.eval (fun j ↦ boolToInt (a (c.vars j))) (charPoly (F[c.predIdx]).pred)) =
      (Φ.constraints.map fun c ↦ boolToInt ((F[c.predIdx]).pred (a ∘ c.vars))) := by
    refine List.map_congr_left fun c _ ↦ eval_charPoly (F[c.predIdx]).pred (a ∘ c.vars)
  refine ⟨?_, ?_⟩
  · rw [CSPInstance.eval_cast_eq_sum, CSPInstance.poly, map_list_sum, List.map_map]
    exact (congrArg List.sum hlist).symm
  · rw [CSPInstance.eval_cast_eq_sum, hlist2]

/-- A Boolean assignment `a : Fin n → Bool` has Hamming weight `k` if it sets precisely `k`
variables to `true` (`article.tex:456`). -/
@[expose] def IsWeightK {n : ℕ} (k : ℕ) (a : Fin n → Bool) : Prop :=
  #(Finset.univ.filter fun i : Fin n ↦ a i = true) = k

/-- Cardinality characterization of `IsWeightK k a`. -/
theorem isWeightK_iff {n : ℕ} (k : ℕ) (a : Fin n → Bool) :
    IsWeightK k a ↔ #(Finset.univ.filter fun i : Fin n ↦ a i = true) = k := Iff.rfl

instance instDecidableIsWeightK {n : ℕ} (k : ℕ) (a : Fin n → Bool) : Decidable (IsWeightK k a) :=
  inferInstanceAs (Decidable (#(Finset.univ.filter fun i : Fin n ↦ a i = true) = k))

/-- Finite set of all weight-`k` assignments on `Fin n` (nonempty iff `k ≤ n`). -/
@[expose] def weightKAssignments (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (IsWeightK k)

/-- Membership in `weightKAssignments n k`. -/
@[simp] theorem mem_weightKAssignments {n k : ℕ} {a : Fin n → Bool} :
    a ∈ weightKAssignments n k ↔ IsWeightK k a := by
  simp [weightKAssignments]

/-- `weightKAssignments n k` is nonempty whenever `k ≤ n`. -/
theorem weightKAssignments_nonempty {n k : ℕ} (hkn : k ≤ n) :
    (weightKAssignments n k).Nonempty := by
  let a : Fin n → Bool := fun i ↦ decide (i.val < k)
  refine ⟨a, mem_weightKAssignments.mpr ?_⟩
  change #(Finset.univ.filter fun i : Fin n ↦ decide (i.val < k) = true) = k
  have hbij : (Finset.univ.filter fun i : Fin n ↦ decide (i.val < k) = true) =
      (Finset.range k).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hkn⟩,
         fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨_, hm, hEq⟩ ↦ hEq ▸ hm⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Maximum number of constraints of `Φ` satisfied by a weight-`k` assignment (`0` if `Φ.n < k`). -/
@[expose] def maxCSPVal {F : ConstraintFamily} (k : ℕ) (Φ : CSPInstance F) : ℕ :=
  (weightKAssignments Φ.n k).sup Φ.eval

/-- Supremum characterization of `maxCSPVal k Φ`. -/
theorem maxCSPVal_eq_sup {F : ConstraintFamily} (k : ℕ) (Φ : CSPInstance F) :
    maxCSPVal k Φ = (weightKAssignments Φ.n k).sup Φ.eval := rfl

/-- Minimum number of constraints of `Φ` satisfied by a weight-`k` assignment (`0` if `Φ.n < k`). -/
@[expose] def minCSPVal {F : ConstraintFamily} (k : ℕ) (Φ : CSPInstance F) : ℕ :=
  if h : (weightKAssignments Φ.n k).Nonempty then
    ((weightKAssignments Φ.n k).image Φ.eval).min' (h.image Φ.eval)
  else 0

/-- `minCSPVal k Φ = 0` when no weight-`k` assignments exist on `Fin Φ.n`. -/
theorem minCSPVal_of_empty {F : ConstraintFamily} {k : ℕ} (Φ : CSPInstance F)
    (hemp : weightKAssignments Φ.n k = ∅) : minCSPVal k Φ = 0 := by
  simp [minCSPVal, hemp]

/-- For every weight-`k` assignment `a`, `Φ.eval a ≤ maxCSPVal k Φ` and `minCSPVal k Φ ≤ Φ.eval a`.
-/
theorem minCSPVal_le_eval_and_eval_le_maxCSPVal {F : ConstraintFamily} {k : ℕ}
    (Φ : CSPInstance F) {a : Fin Φ.n → Bool} (ha : IsWeightK k a) :
    minCSPVal k Φ ≤ Φ.eval a ∧ Φ.eval a ≤ maxCSPVal k Φ := by
  have hmem : a ∈ weightKAssignments Φ.n k := mem_weightKAssignments.mpr ha
  refine ⟨?_, Finset.le_sup (f := Φ.eval) hmem⟩
  unfold minCSPVal
  have hne : (weightKAssignments Φ.n k).Nonempty := ⟨a, hmem⟩
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Φ.eval hmem)

/-- For `k ≤ Φ.n`, there exist weight-`k` assignments attaining `maxCSPVal k Φ` and `minCSPVal k Φ`.
-/
theorem exists_attains_maxCSPVal_and_minCSPVal {F : ConstraintFamily} {k : ℕ}
    (Φ : CSPInstance F) (hkn : k ≤ Φ.n) :
    (∃ a, IsWeightK k a ∧ Φ.eval a = maxCSPVal k Φ) ∧
    (∃ b, IsWeightK k b ∧ Φ.eval b = minCSPVal k Φ) := by
  have hne := weightKAssignments_nonempty hkn
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, hEq⟩ := Finset.exists_mem_eq_sup _ hne Φ.eval
    exact ⟨a, mem_weightKAssignments.mp ha, hEq.symm⟩
  · unfold minCSPVal
    rw [dite_eq_left hne]
    have himg := Finset.min'_mem ((weightKAssignments Φ.n k).image Φ.eval) (hne.image Φ.eval)
    obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp himg
    exact ⟨b, mem_weightKAssignments.mp hb, hEq⟩

/-- Negating every predicate in `F` preserves its length. -/
theorem length_negConstraintFamily (F : ConstraintFamily) :
    (negConstraintFamily F).length = F.length :=
  List.length_map _

/-- Negating every predicate in `F` preserves each predicate's arity. -/
theorem arity_negConstraintFamily_eq (F : ConstraintFamily) (idx : Fin F.length) :
    ((negConstraintFamily F)[idx.cast (length_negConstraintFamily F).symm]).arity =
      (F[idx]).arity := by
  induction F with
  | nil => exact Fin.elim0 idx
  | cons hd tl ih =>
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
    · rfl
    · exact ih idx'

/-- Negating every constraint predicate in `Φ` maps `Φ` to an instance of `negConstraintFamily F`
with `eval = m - Φ.eval a`. -/
@[expose, simps] def negCSPInstance {F : ConstraintFamily} (Φ : CSPInstance F) :
    CSPInstance (negConstraintFamily F) where
  n := Φ.n
  constraints := Φ.constraints.map fun c ↦
    { predIdx := c.predIdx.cast (length_negConstraintFamily F).symm
      vars := fun j ↦ c.vars (j.cast (arity_negConstraintFamily_eq F c.predIdx)) }

private lemma eval_negConstraint_map {F : ConstraintFamily} {n : ℕ}
    (c : CSPConstraint F n) (a : Fin n → Bool) :
    let c' : CSPConstraint (negConstraintFamily F) n :=
      { predIdx := c.predIdx.cast (length_negConstraintFamily F).symm
        vars := fun j ↦ c.vars (j.cast (arity_negConstraintFamily_eq F c.predIdx)) }
    ((negConstraintFamily F)[c'.predIdx]).pred (a ∘ c'.vars) =
      !((F[c.predIdx]).pred (a ∘ c.vars)) := by
  induction F with
  | nil => exact Fin.elim0 c.predIdx
  | cons hd tl ih =>
    rcases c with ⟨idx, vars⟩
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨idx', rfl⟩
    · rfl
    · exact ih ⟨idx', vars⟩

/-- Negating every predicate in `F` preserves `familyMaxArity`. -/
@[simp] theorem familyMaxArity_negConstraintFamily (F : ConstraintFamily) :
    familyMaxArity (negConstraintFamily F) = familyMaxArity F := by
  unfold familyMaxArity negConstraintFamily
  rw [List.map_map]
  rfl

/-- `negCSPInstance Φ` has the exact same flat Word-RAM encoding as `Φ`. -/
@[simp] theorem encodeCSPInstance_negCSPInstance {F : ConstraintFamily} (Φ : CSPInstance F) :
    encodeCSPInstance (negCSPInstance Φ) = encodeCSPInstance Φ := by
  simp only [encodeCSPInstance, negCSPInstance, List.length_map, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun c _ ↦ ?_
  refine congrArg (c.predIdx.val :: ·)
    (List.ext_getElem
      (by rw [List.length_ofFn, List.length_ofFn]; exact arity_negConstraintFamily_eq F c.predIdx)
      fun i hi1 hi2 ↦ ?_)
  simp only [List.getElem_ofFn]
  exact congrArg (fun idx ↦ (c.vars idx).val) (Fin.ext rfl)

/-- `negCSPInstance Φ` has the exact same `scale` parameter as `Φ`. -/
@[simp] theorem scale_negCSPInstance {F : ConstraintFamily} (Φ : CSPInstance F) :
    (negCSPInstance Φ).scale = Φ.scale := by
  simp [CSPInstance.scale, negCSPInstance, length_negConstraintFamily]

/-- Exact evaluation duality `(negCSPInstance Φ).eval a + Φ.eval a = Φ.constraints.length`. -/
theorem eval_negCSPInstance_add {F : ConstraintFamily} (Φ : CSPInstance F) (a : Fin Φ.n → Bool) :
    (negCSPInstance Φ).eval a + Φ.eval a = Φ.constraints.length := by
  rcases Φ with ⟨n, cs⟩
  dsimp only [negCSPInstance, CSPInstance.eval] at a ⊢
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, List.length_cons,
      eval_negConstraint_map c a]
    cases (F[c.predIdx]).pred (a ∘ c.vars)
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

/-- Exact `minCSP_k ↔ maxCSP_k` duality (`article.tex:484`): for `k ≤ Φ.n`,
`minCSPVal k Φ = Φ.constraints.length - maxCSPVal k (negCSPInstance Φ)`. -/
theorem minCSPVal_eq_sub_maxCSPVal_neg {F : ConstraintFamily} {k : ℕ} (Φ : CSPInstance F)
    (hkn : k ≤ Φ.n) :
    minCSPVal k Φ = Φ.constraints.length - maxCSPVal k (negCSPInstance Φ) := by
  obtain ⟨⟨aMax, haMax, hMaxEq⟩, _⟩ :=
    exists_attains_maxCSPVal_and_minCSPVal (negCSPInstance Φ) hkn
  obtain ⟨_, ⟨bMin, hbMin, hMinEq⟩⟩ := exists_attains_maxCSPVal_and_minCSPVal Φ hkn
  have h1 := eval_negCSPInstance_add Φ aMax
  have h2 := eval_negCSPInstance_add Φ bMin
  have hle1 := (minCSPVal_le_eval_and_eval_le_maxCSPVal Φ haMax).1
  have hle2 := (minCSPVal_le_eval_and_eval_le_maxCSPVal (negCSPInstance Φ) hbMin).2
  change _ ≤ maxCSPVal k (negCSPInstance Φ) at hle2
  omega

/-- `maxCSP_k(F)` is solvable in `O(n^γ)` instructions on `Cslib.WordRAM` (`Basis.standard`). -/
@[expose] def MaxCSPAtRate (F : ConstraintFamily) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : CSPInstance F → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ ↦ encodeCSPInstance) time
      (fun Φ w ↦ logWidth kW Φ.scale ≤ w) (maxCSPVal k) ∧
    ∀ (Φ : CSPInstance F) (w : ℕ),
      1 ≤ Φ.n → logWidth kW Φ.scale ≤ w →
      (time Φ w : ℝ) ≤ (K : ℝ) * (Φ.n : ℝ) ^ γ

/-- `minCSP_k(F)` is solvable in `O(n^γ)` instructions on `Cslib.WordRAM` (`Basis.standard`). -/
@[expose] def MinCSPAtRate (F : ConstraintFamily) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : CSPInstance F → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ ↦ encodeCSPInstance) time
      (fun Φ w ↦ logWidth kW Φ.scale ≤ w) (minCSPVal k) ∧
    ∀ (Φ : CSPInstance F) (w : ℕ),
      1 ≤ Φ.n → logWidth kW Φ.scale ≤ w →
      (time Φ w : ℝ) ≤ (K : ℝ) * (Φ.n : ℝ) ^ γ

/-- `maxCSP_k(F)` is solvable in `O(m + n^γ)` instructions on `Cslib.WordRAM` (`Basis.standard`). -/
@[expose] def MaxCSPInLinearPlusRate (F : ConstraintFamily) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : CSPInstance F → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ ↦ encodeCSPInstance) time
      (fun Φ w ↦ logWidth kW Φ.scale ≤ w) (maxCSPVal k) ∧
    ∀ (Φ : CSPInstance F) (w : ℕ),
      1 ≤ Φ.n → logWidth kW Φ.scale ≤ w →
      (time Φ w : ℝ) ≤ (K : ℝ) * ((Φ.constraints.length : ℝ) + (Φ.n : ℝ) ^ γ)

/-- `minCSP_k(F)` is solvable in `O(m + n^γ)` instructions on `Cslib.WordRAM` (`Basis.standard`). -/
@[expose] def MinCSPInLinearPlusRate (F : ConstraintFamily) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : CSPInstance F → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ ↦ encodeCSPInstance) time
      (fun Φ w ↦ logWidth kW Φ.scale ≤ w) (minCSPVal k) ∧
    ∀ (Φ : CSPInstance F) (w : ℕ),
      1 ≤ Φ.n → logWidth kW Φ.scale ≤ w →
      (time Φ w : ℝ) ≤ (K : ℝ) * ((Φ.constraints.length : ℝ) + (Φ.n : ℝ) ^ γ)

/-- Every `O(n^γ)` `maxCSP_k(F)` solver is in particular an `O(m + n^γ)` solver. -/
theorem MaxCSPAtRate.toLinearPlusRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (h : MaxCSPAtRate F k γ) : MaxCSPInLinearPlusRate F k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun Φ w hn hw ↦ (hb Φ w hn hw).trans ?_⟩
  have hm0 : (0 : ℝ) ≤ (Φ.constraints.length : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Every `O(n^γ)` `minCSP_k(F)` solver is in particular an `O(m + n^γ)` solver. -/
theorem MinCSPAtRate.toLinearPlusRate {F : ConstraintFamily} {k : ℕ} {γ : ℝ}
    (h : MinCSPAtRate F k γ) : MinCSPInLinearPlusRate F k γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := h
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun Φ w hn hw ↦ (hb Φ w hn hw).trans ?_⟩
  have hm0 : (0 : ℝ) ≤ (Φ.constraints.length : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Bundled set-of-constraints CSP instance (`Φ.constraints.Nodup`, `article.tex:454, 487`). -/
structure CSPSetInstance (F : ConstraintFamily) where
  /-- Underlying `CSPInstance F`. -/
  inst : CSPInstance F
  /-- No duplicate constraints (`Φ` is a set of constraints). -/
  nodup : inst.constraints.Nodup

/-- `maxCSP_k(F)` on set instances (`Nodup`) in `O(n^γ)` instructions on `Cslib.WordRAM`. -/
@[expose] def MaxCSPSetAtRate (F : ConstraintFamily) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : CSPSetInstance F → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ x ↦ encodeCSPInstance x.inst) time
      (fun x w ↦ logWidth kW x.inst.scale ≤ w) (fun x ↦ maxCSPVal k x.inst) ∧
    ∀ (x : CSPSetInstance F) (w : ℕ),
      1 ≤ x.inst.n → logWidth kW x.inst.scale ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.inst.n : ℝ) ^ γ

/-- `minCSP_k(F)` on set instances (`Nodup`) in `O(n^γ)` instructions on `Cslib.WordRAM`. -/
@[expose] def MinCSPSetAtRate (F : ConstraintFamily) (k : ℕ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R) (time : CSPSetInstance F → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.ComputesInTime (fun _ x ↦ encodeCSPInstance x.inst) time
      (fun x w ↦ logWidth kW x.inst.scale ≤ w) (fun x ↦ minCSPVal k x.inst) ∧
    ∀ (x : CSPSetInstance F) (w : ℕ),
      1 ≤ x.inst.n → logWidth kW x.inst.scale ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.inst.n : ℝ) ^ γ

/-! ### 5. Ternary and Binary Symmetrization (`Observation 4.6`, `article.tex:519–529`) -/

/-- Explicit list of all `6` permutations of `Fin 3` (`S_3`), enabling computable `Code .standard`
constraint emission without `Classical`. -/
@[expose] def permsFin3 : List (Fin 3 → Fin 3) :=
  [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- Explicit 6-element enumeration of `permsFin3`. -/
theorem permsFin3_eq :
    permsFin3 = [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] := rfl

/-- Leading degree-3 coefficient `α` of `f_sym(x, y, z)` (`article.tex:526`). -/
@[expose] def symAlpha (φ : (Fin 3 → Bool) → Bool) : ℤ :=
  6 * charPolyCoeff φ Finset.univ

/-- Quadratic coefficient `β` of `f_sym(x, y, z)` (`article.tex:526`). -/
@[expose] def symBeta (φ : (Fin 3 → Bool) → Bool) : ℤ :=
  2 * (charPolyCoeff φ {0, 1} + charPolyCoeff φ {0, 2} + charPolyCoeff φ {1, 2})

/-- Linear coefficient `γ` of `f_sym(x, y, z)` (`article.tex:526`). -/
@[expose] def symGamma (φ : (Fin 3 → Bool) → Bool) : ℤ :=
  2 * (charPolyCoeff φ {0} + charPolyCoeff φ {1} + charPolyCoeff φ {2})

/-- Constant coefficient `δ` of `f_sym(x, y, z)` (`article.tex:526`). -/
@[expose] def symDelta (φ : (Fin 3 → Bool) → Bool) : ℤ :=
  6 * charPolyCoeff φ ∅

/-- Symmetrized ternary polynomial `f_sym(x, y, z) = ∑_{π ∈ S_3} f(π(x), π(y), π(z))`
(`article.tex:519–527`). -/
noncomputable def symCharPoly3 (φ : (Fin 3 → Bool) → Bool) : MvPolynomial (Fin 3) ℤ :=
  (permsFin3.map fun π ↦ charPoly (fun x ↦ φ (x ∘ π))).sum

/-- `symAlpha φ ≠ 0` if and only if `charDeg φ = 3` (`article.tex:528`). -/
theorem symAlpha_ne_zero_iff (φ : (Fin 3 → Bool) → Bool) :
    symAlpha φ ≠ 0 ↔ charDeg φ = 3 := by
  rw [symAlpha, charDeg_fin_eq_iff (by decide : 0 < 3)]
  omega

/-- Observation 4.6 (`article.tex:520–528`): summing `φ(x ∘ π)` over the `6` permutations `π ∈ S_3`
evaluates to `f_sym(x_0, x_1, x_2) = α x_0 x_1 x_2 + β (x_0 x_1 + x_0 x_2 + x_1 x_2) +
γ (x_0 + x_1 + x_2) + δ`. -/
theorem sum_permsFin3_boolToInt_eq (φ : (Fin 3 → Bool) → Bool) (x : Fin 3 → Bool) :
    (permsFin3.map fun π ↦ boolToInt (φ (x ∘ π))).sum =
      MvPolynomial.eval (fun i ↦ boolToInt (x i)) (symCharPoly3 φ) ∧
    MvPolynomial.eval (fun i ↦ boolToInt (x i)) (symCharPoly3 φ) =
      symAlpha φ * (boolToInt (x 0) * boolToInt (x 1) * boolToInt (x 2)) +
      symBeta φ * (boolToInt (x 0) * boolToInt (x 1) + boolToInt (x 0) * boolToInt (x 2) +
        boolToInt (x 1) * boolToInt (x 2)) +
      symGamma φ * (boolToInt (x 0) + boolToInt (x 1) + boolToInt (x 2)) +
      symDelta φ := by
  have hev : (permsFin3.map fun π ↦ boolToInt (φ (x ∘ π))).sum =
      MvPolynomial.eval (fun i ↦ boolToInt (x i)) (symCharPoly3 φ) := by
    rw [symCharPoly3, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun π _ ↦ ?_)
    dsimp only [Function.comp_apply]
    exact (eval_charPoly (fun y ↦ φ (y ∘ π)) x).symm
  refine ⟨hev, hev.symm.trans ?_⟩
  have hexp (g : Fin 3 → Bool) :
      boolToInt (φ g) =
        charPolyCoeff φ ∅ +
        charPolyCoeff φ {0} * boolToInt (g 0) +
        charPolyCoeff φ {1} * boolToInt (g 1) +
        charPolyCoeff φ {2} * boolToInt (g 2) +
        charPolyCoeff φ {0, 1} * (boolToInt (g 0) * boolToInt (g 1)) +
        charPolyCoeff φ {0, 2} * (boolToInt (g 0) * boolToInt (g 2)) +
        charPolyCoeff φ {1, 2} * (boolToInt (g 1) * boolToInt (g 2)) +
        charPolyCoeff φ Finset.univ * (boolToInt (g 0) * boolToInt (g 1) * boolToInt (g 2)) := by
    rw [← eval_charPoly φ g, charPoly_eq_sum, map_sum]
    have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by decide
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Finset.prod_empty,
      Finset.prod_singleton, map_one]
    rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Fin.prod_univ_three]
    ring
  have p0 : ∀ (a b c : Fin 3), (![a, b, c] : Fin 3 → Fin 3) 0 = a := fun _ _ _ ↦ rfl
  have p1 : ∀ (a b c : Fin 3), (![a, b, c] : Fin 3 → Fin 3) 1 = b := fun _ _ _ ↦ rfl
  have p2 : ∀ (a b c : Fin 3), (![a, b, c] : Fin 3 → Fin 3) 2 = c := fun _ _ _ ↦ rfl
  simp only [permsFin3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hexp,
    Function.comp_apply, p0, p1, p2, symAlpha, symBeta, symGamma, symDelta]
  ring

/-- Explicit list of both permutations of `Fin 2` (`S_2`) for degree-2 symmetrization. -/
@[expose] def permsFin2 : List (Fin 2 → Fin 2) :=
  [![0, 1], ![1, 0]]

/-- Explicit 2-element enumeration of `permsFin2`. -/
theorem permsFin2_eq : permsFin2 = [![0, 1], ![1, 0]] := rfl

/-- Leading quadratic coefficient `α_2` of binary symmetrization `f_sym2(x, y)`. -/
@[expose] def symAlpha2 (φ : (Fin 2 → Bool) → Bool) : ℤ :=
  2 * charPolyCoeff φ Finset.univ

/-- Linear coefficient `β_2` of binary symmetrization `f_sym2(x, y)`. -/
@[expose] def symBeta2 (φ : (Fin 2 → Bool) → Bool) : ℤ :=
  charPolyCoeff φ {0} + charPolyCoeff φ {1}

/-- Constant coefficient `γ_2` of binary symmetrization `f_sym2(x, y)`. -/
@[expose] def symGamma2 (φ : (Fin 2 → Bool) → Bool) : ℤ :=
  2 * charPolyCoeff φ ∅

/-- `symAlpha2 φ ≠ 0` if and only if `charDeg φ = 2`. -/
theorem symAlpha2_ne_zero_iff (φ : (Fin 2 → Bool) → Bool) :
    symAlpha2 φ ≠ 0 ↔ charDeg φ = 2 := by
  rw [symAlpha2, charDeg_fin_eq_iff (by decide : 0 < 2)]
  omega

/-- Binary symmetrization identity: summing `φ(x ∘ π)` over `π ∈ S_2` evaluates to
`symAlpha2 φ * x_0 x_1 + symBeta2 φ * (x_0 + x_1) + symGamma2 φ`. -/
theorem sum_permsFin2_boolToInt_eq (φ : (Fin 2 → Bool) → Bool) (x : Fin 2 → Bool) :
    (permsFin2.map fun π ↦ boolToInt (φ (x ∘ π))).sum =
      symAlpha2 φ * (boolToInt (x 0) * boolToInt (x 1)) +
      symBeta2 φ * (boolToInt (x 0) + boolToInt (x 1)) +
      symGamma2 φ := by
  have hexp (g : Fin 2 → Bool) :
      boolToInt (φ g) =
        charPolyCoeff φ ∅ +
        charPolyCoeff φ {0} * boolToInt (g 0) +
        charPolyCoeff φ {1} * boolToInt (g 1) +
        charPolyCoeff φ Finset.univ * (boolToInt (g 0) * boolToInt (g 1)) := by
    rw [← eval_charPoly φ g, charPoly_eq_sum, map_sum]
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {0}, {1}, Finset.univ} := by decide
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Finset.prod_empty,
      Finset.prod_singleton, map_one]
    rw [Fin.prod_univ_two]
    ring
  have p0 : ∀ (a b : Fin 2), (![a, b] : Fin 2 → Fin 2) 0 = a := fun _ _ ↦ rfl
  have p1 : ∀ (a b : Fin 2), (![a, b] : Fin 2 → Fin 2) 1 = b := fun _ _ ↦ rfl
  simp only [permsFin2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hexp,
    Function.comp_apply, p0, p1, symAlpha2, symBeta2, symGamma2]
  ring

/-! ### 6. Section 1.2 Concrete Predicates and Pure 3-Variable Identification Counterexample -/

/-- `3-NAE(x_0, x_1, x_2)`: true iff not all three bits are equal (`article.tex:182`). -/
@[expose] def nae3 (x : Fin 3 → Bool) : Bool :=
  !(x 0 == x 1 && x 1 == x 2)

/-- `3-AllEqual(x_0, x_1, x_2)`: true iff all three bits are equal (`article.tex:182`). -/
@[expose] def allEqual3 (x : Fin 3 → Bool) : Bool :=
  x 0 == x 1 && x 1 == x 2

/-- `Sort(x_0, x_1, x_2, x_3)`: true iff the bit string `x_0 x_1 x_2 x_3` is sorted ascending or
descending (`article.tex:183`). -/
@[expose] def sort4 (x : Fin 4 → Bool) : Bool :=
  (x 0 ≤ x 1 && x 1 ≤ x 2 && x 2 ≤ x 3) || (x 3 ≤ x 2 && x 2 ≤ x 1 && x 1 ≤ x 0)

/-- Boolean formula for `sort4 x`. -/
theorem sort4_eq (x : Fin 4 → Bool) :
    sort4 x = ((x 0 ≤ x 1 && x 1 ≤ x 2 && x 2 ≤ x 3) ||
      (x 3 ≤ x 2 && x 2 ≤ x 1 && x 1 ≤ x 0)) := rfl

/-- `Select(x_0, x_1, x_2)`: `if x_0 then x_1 else x_2` (`article.tex:184`). -/
@[expose] def select3 (x : Fin 3 → Bool) : Bool :=
  if x 0 then x 1 else x 2

/-- `XOR_4(x_0, x_1, x_2, x_3) = x_0 ^^ x_1 ^^ x_2 ^^ x_3`. -/
@[expose] def xor4 (x : Fin 4 → Bool) : Bool :=
  x 0 ^^ x 1 ^^ x 2 ^^ x 3

/-- Exact degree-`2` verification for `3-NAE`, `3-AllEqual`, `Sort_4`, and `Select_3`
(`article.tex:180–185`). -/
theorem section1_degree_two_examples :
    charDeg nae3 = 2 ∧ charDeg allEqual3 = 2 ∧ charDeg sort4 = 2 ∧ charDeg select3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charDeg_eq_sup]; decide
  · rw [charDeg_eq_sup]; decide
  · rw [charDeg_eq_sup]; decide
  · rw [charDeg_eq_sup]; decide

/-- `XOR_4` has characteristic degree `4 ≥ 3`, yet for **every** pure 3-variable identification
`σ : Fin 4 → Fin 3`, `y ↦ xor4 (y ∘ σ)` has characteristic degree at most `2 ≠ 3` (refuting the
pure variable-identification sentence in `article.tex:511`; zero-pinning via
`exists_pinZero_restrict_charDeg_eq_three` yields `XOR_3` of degree `3`). -/
theorem xor4_charDeg_four_and_no_pure_threeVarId :
    charDeg xor4 = 4 ∧
    ∀ σ : Fin 4 → Fin 3, charDeg (fun y : Fin 3 → Bool ↦ xor4 (y ∘ σ)) ≤ 2 := by
  refine ⟨by rw [charDeg_eq_sup]; decide, fun σ ↦ ?_⟩
  have h0 : ∀ (σ : Fin 4 → Fin 3), charPolyCoeff (fun y : Fin 3 → Bool ↦ xor4 (y ∘ σ))
      Finset.univ = 0 := by decide
  by_contra hgt
  have hge3 : 3 ≤ charDeg (fun y : Fin 3 → Bool ↦ xor4 (y ∘ σ)) := by omega
  have heq3 : charDeg (fun y : Fin 3 → Bool ↦ xor4 (y ∘ σ)) = 3 :=
    le_antisymm (charDeg_fin_le _) hge3
  exact ((charDeg_fin_eq_iff (by decide : 0 < 3) _).mp heq3) (h0 σ)

end Papers.arxiv_2505_17314

end

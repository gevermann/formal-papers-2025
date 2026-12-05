module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessie Pitsillides, "Segre Characteristic
   Equivalence", arXiv:2506.12065 (v1), https://arxiv.org/abs/2506.12065v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2506_12065.RankPattern

/-!
# Theorem 2: Enumeration of Segre Equivalence Classes

Formalization of Theorem 2 of *Segre Characteristic Equivalence*
(Jessie Pitsillides, `arXiv:2506.12065v1`, Section 2, lines 273–276 and 367–371):

- **Realizability** (`exists_segreCharacteristic_eq`, `surjective_segreCharacteristic`): over any
  algebraically closed field $K$ (which is necessarily infinite), every `S : SegreCharacteristic n`
  is realized by an explicit Jordan normal matrix `A : Matrix (Fin n) (Fin n) K` obtained by
  assigning distinct eigenvalues in $K$ to the parts of `S`.
- **Quotient equivalence** (`segreEquivQuotientEquiv`): canonical bijection
  `Quotient (segreSetoid n K) ≃ SegreCharacteristic n` between Segre equivalence classes of
  $n \times n$ matrices and Segre characteristics of dimension $n$.
- **Theorem 2** (`card_segreCharacteristic`, `natCard_segreEquiv_quotient`,
  `natCard_segreEquiv_quotient_complex`, `card_segreEquiv_quotient`): there are $P(n)$
  (`partitionOfPartition n`, OEIS A001970) Segre equivalence classes of $n \times n$ matrices over
  $K$ (and in particular over $\mathbb{C}$).
- **Partition-fiber decomposition** (`underlyingPartition`,
  `partitionOfPartition_eq_sum_partition`): decomposing Segre characteristics according to their
  underlying partition $\lambda \vdash n$ of Jordan block multiplicities expresses $P(n)$ as
  $\sum_{\lambda \vdash n} \prod_{k=1}^n \binom{p(k) + m_k(\lambda) - 1}{m_k(\lambda)}$.

## Source correspondence
- `MAIN.tex`, Section 2 (`lines 273–276`, `334–337`, `367–371`):
  Theorem 2 (*There are $P(n)$ Segre Characteristic equivalent matrices of dimension $n$*),
  counting Segre equivalence classes via partitions of partitions $P(n)$.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_12065

open scoped Finset

private lemma sum_flatMap_nat {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-! ### 1. Realizability of every Segre characteristic over an algebraically closed field -/

section Realizability

variable {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]

private noncomputable def realizationBlocks (S : SegreCharacteristic n) : List (ℕ × K) :=
  let L := S.parts.toList
  let ev : Fin L.length → K := fun g ↦ Infinite.natEmbedding K g.1
  (List.finRange L.length).flatMap fun g ↦
    ((L[g]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev g)

private lemma mem_realizationBlocks_iff (S : SegreCharacteristic n) (x : ℕ × K) :
    x ∈ realizationBlocks (K := K) S ↔
      ∃ g : Fin S.parts.toList.length,
        x.1 ∈ (S.parts.toList[g]).2.parts ∧ x.2 = Infinite.natEmbedding K g.1 := by
  simp only [realizationBlocks, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Multiset.mem_sort]
  constructor
  · rintro ⟨g, b, hb, rfl⟩
    exact ⟨g, hb, rfl⟩
  · rintro ⟨g, hx1, hx2⟩
    refine ⟨g, x.1, hx1, ?_⟩
    exact Prod.ext rfl hx2.symm

private lemma realizationBlocks_fst_pos (S : SegreCharacteristic n)
    {x : ℕ × K} (hx : x ∈ realizationBlocks (K := K) S) : 0 < x.1 := by
  rcases (mem_realizationBlocks_iff (K := K) S x).mp hx with ⟨g, hx1, _⟩
  exact (S.parts.toList[g]).2.parts_pos hx1

private lemma sum_realizationBlocks_fst (S : SegreCharacteristic n) :
    ((realizationBlocks (K := K) S).map Prod.fst).sum = n := by
  let L := S.parts.toList
  have h1 :
      ((realizationBlocks (K := K) S).map Prod.fst).sum =
        ((List.finRange L.length).map fun g : Fin L.length ↦ (L[g]).1).sum := by
    dsimp only [realizationBlocks]
    rw [List.map_flatMap, sum_flatMap_nat]
    congr 1
    refine List.map_congr_left fun g _ ↦ ?_
    rw [List.map_map]
    have hid : (Prod.fst ∘ fun b : ℕ ↦ (b, Infinite.natEmbedding K g.1)) = id := rfl
    rw [hid, List.map_id]
    exact Nat.Partition.sum_sort_parts (L[g]).2
  have h2 :
      ((List.finRange L.length).map fun g : Fin L.length ↦ (L[g]).1).sum =
        (L.map Sigma.fst).sum := by
    have hfin : (List.finRange L.length).map (fun g : Fin L.length ↦ L[g]) = L :=
      List.map_getElem_finRange L
    calc
      ((List.finRange L.length).map fun g : Fin L.length ↦ (L[g]).1).sum
          = (((List.finRange L.length).map fun g : Fin L.length ↦ L[g]).map Sigma.fst).sum := by
              rw [List.map_map]
              rfl
      _ = (L.map Sigma.fst).sum := by rw [hfin]
  have h3 : (L.map Sigma.fst).sum = n := by
    have hcoe : (L : Multiset (Σ m : ℕ, Nat.Partition m)) = S.parts := Multiset.coe_toList S.parts
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hcoe]
    exact S.parts_sum
  omega

private lemma filter_realizationBlocks_snd [DecidableEq K] (S : SegreCharacteristic n)
    (g : Fin S.parts.toList.length) :
    (((realizationBlocks (K := K) S).filter fun x ↦ x.2 = Infinite.natEmbedding K g.1).map
        Prod.fst : Multiset ℕ) = (S.parts.toList[g]).2.parts := by
  let L := S.parts.toList
  let ev : Fin L.length → K := fun j ↦ Infinite.natEmbedding K j.1
  have hev_inj : Function.Injective ev :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have hfilt :
      (realizationBlocks (K := K) S).filter (fun x ↦ x.2 = ev g) =
        ((L[g]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev g) := by
    dsimp only [realizationBlocks]
    rw [List.filter_flatMap]
    have hcongr :
        (List.finRange L.length).map
            (fun j : Fin L.length ↦
              (((L[j]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev j)).filter
                (fun x ↦ x.2 = ev g)) =
          (List.finRange L.length).map
            (fun j : Fin L.length ↦
              if j = g then ((L[g]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev g) else []) := by
      refine List.map_congr_left fun j _ ↦ ?_
      by_cases hjg : j = g
      · subst hjg
        simp only [↓reduceIte, List.filter_eq_self, List.mem_map, decide_eq_true_eq,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, implies_true]
      · simp only [hjg, ↓reduceIte, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro _ _
        exact hev_inj.ne hjg
    change ((List.finRange L.length).map
      (fun j : Fin L.length ↦
        (((L[j]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev j)).filter
          (fun x ↦ x.2 = ev g))).flatten = _
    rw [hcongr]
    change ((List.finRange L.length).flatMap
      (fun j : Fin L.length ↦
        if j = g then ((L[g]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev g) else [])) = _
    have hflat :
        ∀ (l : List (Fin L.length)) (hg : g ∈ l) (hnodup : l.Nodup),
          (l.flatMap fun j ↦
            if j = g then ((L[g]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev g) else []) =
          ((L[g]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev g) := by
      intro l
      induction l with
      | nil => intro hg; simp at hg
      | cons a l ih =>
          intro hg hnodup
          rw [List.nodup_cons] at hnodup
          rw [List.flatMap_cons]
          by_cases hag : a = g
          · subst hag
            have hnil :
                (l.flatMap fun j ↦
                  if j = a then ((L[a]).2.parts.sort (· ≥ ·)).map fun b ↦ (b, ev a) else []) =
                  [] := by
              rw [List.flatMap_eq_nil_iff]
              intro j hj
              have hja : j ≠ a := fun h ↦ hnodup.1 (h ▸ hj)
              simp only [hja, ↓reduceIte]
            simp only [↓reduceIte]
            rw [hnil, List.append_nil]
          · have hgl : g ∈ l := (List.mem_cons.mp hg).resolve_left (Ne.symm hag)
            simp only [hag, ↓reduceIte, List.nil_append]
            exact ih hgl hnodup.2
    exact hflat (List.finRange L.length) (List.mem_finRange g) (List.nodup_finRange L.length)
  rw [hfilt, List.map_map]
  have hid : (Prod.fst ∘ fun b : ℕ ↦ (b, ev g)) = id := rfl
  rw [hid, List.map_id, Multiset.sort_eq]

/-- **Realizability of Segre characteristics**: over any algebraically closed field $K$, every
`S : SegreCharacteristic n` is realized by an explicit Jordan normal matrix
`A : Matrix (Fin n) (Fin n) K`. -/
theorem exists_segreCharacteristic_eq (S : SegreCharacteristic n) :
    ∃ A : Matrix (Fin n) (Fin n) K, segreCharacteristic A = S := by
  classical
  let B := realizationBlocks (K := K) S
  let p := B.length
  let r : Fin p → ℕ := fun i ↦ (B[i]).1
  let μ : Fin p → K := fun i ↦ (B[i]).2
  have hsum : ∑ i : Fin p, r i = n := by
    have hget : ∑ i : Fin p, r i = (B.map Prod.fst).sum := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [p]) fun k hk1 hk2 ↦ ?_
      simp [r]
    rw [hget]
    exact sum_realizationBlocks_fst (K := K) S
  have hr : ∀ i : Fin p, 0 < r i :=
    fun i ↦ realizationBlocks_fst_pos (K := K) S (List.getElem_mem _)
  let J := Matrix.jordanNormalMatrix r μ hsum
  refine ⟨J, SegreCharacteristic.ext ?_⟩
  let L := S.parts.toList
  let ev : Fin L.length → K := fun g ↦ Infinite.natEmbedding K g.1
  have hev_inj : Function.Injective ev :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have hfiber_parts (g : Fin L.length) :
      ((Finset.univ.filter fun i : Fin p ↦ μ i = ev g).val.map r) = (L[g]).2.parts := by
    have hmult :
        ((Finset.univ.filter fun i : Fin p ↦ μ i = ev g).val.map r) =
          (((B.filter fun x ↦ x.2 = ev g).map Prod.fst : List ℕ) : Multiset ℕ) := by
      have hfin :
          ((Finset.univ.filter fun i : Fin p ↦ μ i = ev g).val.map r) =
            ((((List.finRange p).filter fun i : Fin p ↦ μ i = ev g).map r : List ℕ) :
              Multiset ℕ) := by
        rfl
      rw [hfin]
      congr 1
      have hB : B = (List.finRange p).map fun i : Fin p ↦ B[i] :=
        (List.map_getElem_finRange B).symm
      conv_rhs => rw [hB, List.filter_map]
      simp [r, μ, Function.comp_def]
    rw [hmult]
    exact filter_realizationBlocks_snd (K := K) S g
  have hspec : spectrumFinset J = Finset.univ.image ev := by
    ext lam
    rw [mem_spectrumFinset, Finset.mem_image, nullityPattern_jordanNormalMatrix_self]
    constructor
    · rintro ⟨_, (hpos : 0 < ∑ i with μ i = lam, r i)⟩
      rw [Finset.sum_pos_iff] at hpos
      rcases hpos with ⟨i, hi, _⟩
      have hmemB : B[i] ∈ B := List.getElem_mem _
      rcases (mem_realizationBlocks_iff (K := K) S B[i]).mp hmemB with ⟨g, _, hμg⟩
      exact ⟨g, Finset.mem_univ g, hμg.symm.trans (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨g, _, rfl⟩
      have hsum_g : ∑ i with μ i = ev g, r i = (L[g]).1 := by
        have h1 : ∑ i with μ i = ev g, r i =
            ((Finset.univ.filter fun i : Fin p ↦ μ i = ev g).val.map r).sum := rfl
        rw [h1, hfiber_parts g, (L[g]).2.parts_sum]
      have hpos_g : 0 < (L[g]).1 := S.parts_pos (Multiset.mem_toList.mp (List.getElem_mem _))
      refine ⟨?_, by omega⟩
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
        Matrix.charpoly_of_isUpperTriangular _
          (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum),
        Polynomial.eval_prod]
      have hnonempty : ∃ b, b ∈ (L[g]).2.parts.sort (· ≥ ·) := by
        have hs := Nat.Partition.sum_sort_parts (L[g]).2
        cases hsort : (L[g]).2.parts.sort (· ≥ ·) with
        | nil => rw [hsort, List.sum_nil] at hs; omega
        | cons b tl => exact ⟨b, List.mem_cons_self⟩
      rcases hnonempty with ⟨b, hb⟩
      have hbB : (b, ev g) ∈ B := by
        rw [mem_realizationBlocks_iff (K := K)]
        exact ⟨g, (Multiset.mem_sort (· ≥ ·)).mp hb, rfl⟩
      rcases List.mem_iff_getElem.mp hbB with ⟨idx, hidx, hget⟩
      let i₀ : Fin p := ⟨idx, hidx⟩
      refine Finset.prod_eq_zero (i := Fin.cast hsum (finSigmaFinEquiv ⟨i₀, ⟨0, hr i₀⟩⟩))
        (Finset.mem_univ _) ?_
      have hdiag : J
          (Fin.cast hsum (finSigmaFinEquiv ⟨i₀, ⟨0, hr i₀⟩⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i₀, ⟨0, hr i₀⟩⟩)) = ev g := by
        dsimp only [J]
        rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply]
        have hμi₀ : μ i₀ = ev g := congrArg Prod.snd hget
        simp [hμi₀]
      dsimp only [J] at hdiag
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hdiag, sub_self]
  rw [segreCharacteristic_def, hspec, Finset.image_val_of_injOn (hev_inj.injOn)]
  have hfin : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset _) :=
    rfl
  rw [hfin, Multiset.map_map]
  change (((List.finRange L.length).map
      ((fun lam ↦ (⟨nullityPattern J lam n, jordanBlockPartitionFromRank J lam⟩ :
        Σ m : ℕ, Nat.Partition m)) ∘ ev) : List _) : Multiset _) = S.parts
  have hmap_eq :
      ((List.finRange L.length).map
          ((fun lam ↦ (⟨nullityPattern J lam n, jordanBlockPartitionFromRank J lam⟩ :
            Σ m : ℕ, Nat.Partition m)) ∘ ev)) =
        (List.finRange L.length).map fun g : Fin L.length ↦ L[g.1] := by
    refine List.map_congr_left fun g _ ↦ ?_
    dsimp only [Function.comp_apply]
    have hnull_g : nullityPattern J (ev g) n = (L[g]).1 := by
      rw [nullityPattern_jordanNormalMatrix_self]
      change ((Finset.univ.filter fun i : Fin p ↦ μ i = ev g).val.map r).sum = (L[g]).1
      rw [hfiber_parts g, (L[g]).2.parts_sum]
    refine Sigma.ext hnull_g ?_
    have hparts_g := jordanBlockPartitionFromRank_jordanNormalMatrix_parts r μ hsum hr (ev g)
    rw [hfiber_parts g] at hparts_g
    have hheq : HEq (jordanBlockPartitionFromRank J (ev g)).parts (L[g]).2.parts := by
      rw [hparts_g]
    have hmk : ∀ (m₁ m₂ : ℕ) (p₁ : Nat.Partition m₁) (p₂ : Nat.Partition m₂),
        m₁ = m₂ → HEq p₁.parts p₂.parts → HEq p₁ p₂ := by
      rintro m _ p₁ p₂ rfl hp
      exact heq_of_eq (Nat.Partition.ext (eq_of_heq hp))
    exact hmk _ _ _ _ hnull_g hheq
  rw [hmap_eq, List.map_getElem_finRange]
  exact Multiset.coe_toList S.parts

end Realizability

/-- Surjectivity of `segreCharacteristic : Matrix (Fin n) (Fin n) K → SegreCharacteristic n`
over any algebraically closed field $K$. -/
theorem surjective_segreCharacteristic (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    Function.Surjective (segreCharacteristic (n := n) (K := K)) :=
  exists_segreCharacteristic_eq

/-- Canonical equivalence `Quotient (segreSetoid n K) ≃ SegreCharacteristic n` between Segre
equivalence classes of $n \times n$ matrices and Segre characteristics of dimension $n$. -/
noncomputable def segreEquivQuotientEquiv (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    Quotient (segreSetoid n K) ≃ SegreCharacteristic n :=
  Equiv.ofBijective
    (Quotient.lift segreCharacteristic fun _ _ h ↦ h)
    ⟨fun a b h ↦ Quotient.inductionOn₂ a b (fun _ _ hab ↦ Quotient.sound hab) h,
     fun S ↦ let ⟨A, hA⟩ := exists_segreCharacteristic_eq (K := K) S; ⟨⟦A⟧, hA⟩⟩

/-! ### 2. Theorem 2: Counting Segre equivalence classes via partitions of partitions -/

/-- The total number of Segre characteristics of dimension `n` equals $P(n)$
(`partitionOfPartition n`). -/
theorem card_segreCharacteristic (n : ℕ) :
    Fintype.card (SegreCharacteristic n) = partitionOfPartition n := by
  rw [Fintype.card_congr (segreCharacteristicEquivColoredPartition n),
    Combinatorics.card_coloredPartition, partitionOfPartition_def]

/-- **Theorem 2** (`MAIN.tex`, Theorem 2, `Nat.card` form): over any algebraically closed field
$K$, there are $P(n)$ (`partitionOfPartition n`, OEIS A001970) Segre Characteristic equivalence
classes of $n \times n$ matrices. -/
theorem natCard_segreEquiv_quotient (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K] :
    Nat.card (Quotient (segreSetoid n K)) = partitionOfPartition n := by
  rw [Nat.card_congr (segreEquivQuotientEquiv n K), Nat.card_eq_fintype_card,
    card_segreCharacteristic]

/-- **Theorem 2 (`Fintype.card` form)**: for any `[Fintype (Quotient (segreSetoid n K))]`, the
number of Segre equivalence classes equals $P(n)$. -/
theorem card_segreEquiv_quotient (n : ℕ) (K : Type*) [Field K] [IsAlgClosed K]
    [Fintype (Quotient (segreSetoid n K))] :
    Fintype.card (Quotient (segreSetoid n K)) = partitionOfPartition n := by
  rw [Fintype.card_congr (segreEquivQuotientEquiv n K), card_segreCharacteristic]

/-- **Theorem 2 over $\mathbb{C}$**: there are $P(n)$ Segre Characteristic equivalence classes of
$n \times n$ complex matrices. -/
theorem natCard_segreEquiv_quotient_complex (n : ℕ) :
    Nat.card (Quotient (segreSetoid n ℂ)) = partitionOfPartition n :=
  natCard_segreEquiv_quotient n ℂ

/-! ### 3. Underlying partition of block-size sums and multiset-combination formula -/

/-- The underlying partition $\lambda \vdash n$ obtained from a Segre characteristic by recording
the algebraic multiplicities (sum of Jordan block sizes) of each distinct eigenvalue. -/
def underlyingPartition {n : ℕ} (S : SegreCharacteristic n) : Nat.Partition n where
  parts := S.parts.map Sigma.fst
  parts_pos hm := by
    rcases Multiset.mem_map.mp hm with ⟨x, hx, rfl⟩
    exact S.parts_pos hx
  parts_sum := S.parts_sum

@[simp]
theorem underlyingPartition_parts {n : ℕ} (S : SegreCharacteristic n) :
    (underlyingPartition S).parts = S.parts.map Sigma.fst := by rfl

private noncomputable def segreFiberParts (n : ℕ)
    (g : ∀ k : Finset.Icc 1 n, Multiset k.1.Partition) :
    Multiset (Σ m : ℕ, Nat.Partition m) :=
  (Finset.Icc 1 n).attach.val.bind fun k ↦
    (g k).map fun μ ↦ (⟨k.1, μ⟩ : Σ m : ℕ, Nat.Partition m)

private lemma count_segreFiberParts (n : ℕ)
    (g : ∀ k : Finset.Icc 1 n, Multiset k.1.Partition)
    (x : Σ m : ℕ, Nat.Partition m) :
    (segreFiberParts n g).count x =
      if hx : x.1 ∈ Finset.Icc 1 n then (g ⟨x.1, hx⟩).count x.2 else 0 := by
  rw [segreFiberParts, Multiset.count_bind]
  change ∑ k ∈ (Finset.Icc 1 n).attach,
      ((g k).map fun μ ↦ (⟨k.1, μ⟩ : Σ m : ℕ, Nat.Partition m)).count x = _
  by_cases hx : x.1 ∈ Finset.Icc 1 n
  · simp only [hx, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨x.1, hx⟩]
    · rcases x with ⟨xm, xp⟩
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      refine congrArg (@Multiset.card _) ?_
      ext μ
      simp only [Sigma.mk.inj_iff, heq_iff_eq, true_and]
    · intro k _ hk
      rw [Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨μ, _, heq⟩
      exact hk (Subtype.ext (congrArg Sigma.fst heq))
    · intro hnot
      exact False.elim (hnot (Finset.mem_attach _ _))
  · simp only [hx, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro k _
    rw [Multiset.count_eq_zero]
    intro hmem
    rcases Multiset.mem_map.mp hmem with ⟨μ, _, heq⟩
    have hfst : k.1 = x.1 := congrArg Sigma.fst heq
    exact hx (hfst ▸ k.2)

private lemma map_fst_segreFiberParts (n : ℕ) (lam : Nat.Partition n)
    (g : ∀ k : Finset.Icc 1 n, Multiset k.1.Partition)
    (hg : ∀ k, (g k).card = lam.parts.count k.1) :
    (segreFiberParts n g).map Sigma.fst = lam.parts := by
  refine Multiset.ext.mpr fun m ↦ ?_
  rw [Multiset.count_map]
  by_cases hm : m ∈ Finset.Icc 1 n
  · have hfilt :
        (segreFiberParts n g).filter (fun x ↦ m = x.1) =
          (g ⟨m, hm⟩).map fun μ ↦ (⟨m, μ⟩ : Σ r : ℕ, Nat.Partition r) := by
      refine Multiset.ext.mpr fun x ↦ ?_
      rw [Multiset.count_filter, count_segreFiberParts]
      by_cases hmx : m = x.1
      · rcases x with ⟨xm, xp⟩
        dsimp only at hmx
        subst hmx
        simp only [↓reduceIte, hm, ↓reduceDIte]
        rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
        refine congrArg (@Multiset.card _) ?_
        ext μ
        simp only [Sigma.mk.inj_iff, heq_iff_eq, true_and]
      · simp only [hmx, ↓reduceIte]
        symm
        rw [Multiset.count_eq_zero]
        intro hmem
        rcases Multiset.mem_map.mp hmem with ⟨μ, _, heq⟩
        exact hmx (congrArg Sigma.fst heq)
    rw [hfilt, Multiset.card_map, hg ⟨m, hm⟩]
  · rw [Multiset.card_eq_zero.mpr, Multiset.count_eq_zero.mpr]
    · intro hmem
      rw [Finset.mem_Icc] at hm
      exact hm ⟨lam.parts_pos hmem, lam.le_of_mem_parts hmem⟩
    · rw [Multiset.filter_eq_nil]
      intro x hx hmx
      rw [segreFiberParts, Multiset.mem_bind] at hx
      rcases hx with ⟨k, _, hμ⟩
      rcases Multiset.mem_map.mp hμ with ⟨μ, _, heq⟩
      have hkm : k.1 = m := (congrArg Sigma.fst heq).trans hmx.symm
      exact hm (hkm ▸ k.2)

private lemma count_pmap_filter_fst (s : Multiset (Σ m : ℕ, Nat.Partition m))
    (k : ℕ) (μ : Nat.Partition k) :
    ((s.filter fun x ↦ x.1 = k).pmap
        (fun (x : Σ m : ℕ, Nat.Partition m) (hx : x.1 = k) ↦ hx ▸ x.2)
        (fun _ hx ↦ (Multiset.mem_filter.mp hx).2)).count μ =
      s.count ⟨k, μ⟩ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons]
    by_cases ha : a.1 = k
    · simp only [ha, ↓reduceIte, Multiset.singleton_add, Multiset.pmap_cons]
      rcases a with ⟨am, ap⟩
      dsimp only at ha
      subst ha
      simp only [Multiset.count_cons, Sigma.mk.inj_iff, heq_iff_eq, true_and]
      rw [ih, add_comm]
    · simp only [ha, ↓reduceIte, zero_add, Multiset.count_cons]
      have hne : (⟨k, μ⟩ : Σ m : ℕ, Nat.Partition m) ≠ a :=
        fun h ↦ ha (congrArg Sigma.fst h).symm
      simp only [hne, ↓reduceIte, add_zero]
      exact ih

private lemma filter_pmap_segreFiberParts (n : ℕ)
    (g : ∀ j : Finset.Icc 1 n, Multiset j.1.Partition) (k : Finset.Icc 1 n) :
    ((segreFiberParts n g).filter fun x ↦ x.1 = k.1).pmap
        (fun (x : Σ m : ℕ, Nat.Partition m) (hx : x.1 = k.1) ↦ hx ▸ x.2)
        (fun _ hx ↦ (Multiset.mem_filter.mp hx).2) = g k := by
  refine Multiset.ext.mpr fun μ ↦ ?_
  rw [count_pmap_filter_fst, count_segreFiberParts]
  simp only [k.2, ↓reduceDIte]

private noncomputable def segreFiberEquivSym (n : ℕ) (lam : Nat.Partition n) :
    {S : SegreCharacteristic n // underlyingPartition S = lam} ≃
      ∀ k : Finset.Icc 1 n, Sym k.1.Partition (lam.parts.count k.1) where
  toFun S k :=
    ⟨(S.1.parts.filter fun x ↦ x.1 = k.1).pmap
        (fun (x : Σ m : ℕ, Nat.Partition m) (hx : x.1 = k.1) ↦ hx ▸ x.2)
        (fun _ hx ↦ (Multiset.mem_filter.mp hx).2),
      by
        rw [Multiset.card_pmap]
        have hcnt :
            Multiset.count k.1 (S.1.parts.map Sigma.fst) = Multiset.count k.1 lam.parts :=
          congrArg (fun M ↦ Multiset.count k.1 M) (congrArg Nat.Partition.parts S.2)
        rw [Multiset.count_map] at hcnt
        have hfilter_eq :
            (S.1.parts.filter fun x ↦ x.1 = k.1) = (S.1.parts.filter fun x ↦ k.1 = x.1) := by
          congr 1
          ext x
          exact eq_comm
        rw [hfilter_eq]
        exact hcnt⟩
  invFun f :=
    ⟨{ parts := segreFiberParts n (fun k ↦ (f k).1)
       parts_pos := by
         intro x hx
         rw [segreFiberParts, Multiset.mem_bind] at hx
         rcases hx with ⟨k, _, hμ⟩
         rcases Multiset.mem_map.mp hμ with ⟨_, _, rfl⟩
         exact (Finset.mem_Icc.mp k.2).1
       parts_sum := by
         rw [map_fst_segreFiberParts n lam (fun k ↦ (f k).1) (fun k ↦ (f k).2)]
         exact lam.parts_sum },
     Nat.Partition.ext (map_fst_segreFiberParts n lam (fun k ↦ (f k).1) (fun k ↦ (f k).2))⟩
  left_inv S := by
    refine Subtype.ext (SegreCharacteristic.ext (Multiset.ext.mpr fun x ↦ ?_))
    dsimp only
    rw [count_segreFiberParts]
    by_cases hx : x.1 ∈ Finset.Icc 1 n
    · simp only [hx, ↓reduceDIte, count_pmap_filter_fst]
    · simp only [hx, ↓reduceDIte]
      symm
      rw [Multiset.count_eq_zero]
      intro hmem
      rw [Finset.mem_Icc] at hx
      have hle : x.1 ≤ n := by
        calc
          x.1 ≤ (S.1.parts.map Sigma.fst).sum :=
            Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨x, hmem, rfl⟩)
          _ = n := S.1.parts_sum
      exact hx ⟨S.1.parts_pos hmem, hle⟩
  right_inv f := by
    funext k
    exact Subtype.ext (filter_pmap_segreFiberParts n (fun j ↦ (f j).1) k)

/-- **Partition-fiber decomposition of $P(n)$** (`MAIN.tex`, Section 2, lines 274–276, 334–337):
grouping Segre characteristics of dimension `n` by their underlying partition
$\lambda \vdash n$ of eigenvalue algebraic multiplicities yields
$$P(n) = \sum_{\lambda \vdash n} \prod_{k=1}^{n} \binom{p(k) + m_k(\lambda) - 1}{m_k(\lambda)}.$$ -/
theorem partitionOfPartition_eq_sum_partition (n : ℕ) :
    partitionOfPartition n =
      ∑ lam : Nat.Partition n, ∏ k ∈ Finset.Icc 1 n,
        Nat.multichoose (Fintype.card k.Partition) (lam.parts.count k) := by
  rw [← card_segreCharacteristic n,
    Fintype.card_congr (Equiv.sigmaFiberEquiv underlyingPartition).symm,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Fintype.card_congr (segreFiberEquivSym n lam), Fintype.card_pi]
  simp only [Sym.card_sym_eq_multichoose]
  exact Finset.prod_attach (Finset.Icc 1 n) fun k ↦
    Nat.multichoose (Fintype.card k.Partition) (lam.parts.count k)

end Papers.arxiv_2506_12065

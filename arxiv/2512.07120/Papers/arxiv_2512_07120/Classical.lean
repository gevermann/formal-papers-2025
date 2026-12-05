module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import PaperLib.Combinatorics.SimpleGraph.KTree
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Proper Coloring of `2`-Trees (`arXiv:2512.07120`, Section 3)

This module formalizes Proposition 1 (`prop:classical`, `main.tex:121–143`) on the uniformity of
classical chromatic polynomials and partition vectors across all `2`-trees on `n ≥ 3` vertices.

## Main definitions

* `classicalChromaticPolynomial`: the classical chromatic polynomial $P_G^{\text{classic}}(X) \in
  \mathbb{Z}[X]$ expanded in the falling-factorial basis via `SimpleGraph.colorPartitionCount`.

## Main results

* `eval_classicalChromaticPolynomial`:
  $P_G^{\text{classic}}(k) = |\mathrm{Coloring}(G, \mathrm{Fin}\,k)|$.
* `classicalChromaticPolynomial_of_isTwoTree`: every `2`-tree on `n` vertices has classical
  chromatic polynomial $X(X - 1)(X - 2)^{n - 2}$ (`prop:classical`, `main.tex:125`).
* `colorPartitionCount_of_isTwoTree`: sharp repair of `prop:classical` (`main.tex:129–134`),
  proving $r_k^{\text{classic}}(G) = S(n - 2, k - 2)$ for $3 \le k \le n$ (and $0$ otherwise),
  in particular $r_3^{\text{classic}}(G) = 1$.
* `classical_uniformity_of_isTwoTree`: all `2`-trees on the same number of vertices share the
  same classical chromatic polynomial and classical partition vector.
* `prop_classical_k3_counterexample`, `prop_classical_k3_disproof`,
  `prop_classical_k4_counterexample`: explicit standard-Lean-axioms disproofs of the literal
  expressions $2^{n-2}$ (for $k = 3$) and $S(n-2, k-3) \cdot 2^{k-2}$ (for $4 \le k \le n$)
  printed in `main.tex:129–134`.
-/

public section

open Finset SimpleGraph Polynomial

namespace Papers.arxiv_2512_07120

/-! ### 1. Classical Chromatic Polynomial and Falling-Factorial Uniqueness -/

section ClassicalChromaticPolynomial

/-- The classical chromatic polynomial $P_G^{\text{classic}}(X) \in \mathbb{Z}[X]$ of a finite
simple graph `G`, defined in the falling-factorial basis from `SimpleGraph.colorPartitionCount`:
$P_G^{\text{classic}}(X) = \sum_{j=0}^{|V|} r_j^{\text{classic}}(G) \cdot X^{(j)}$. -/
noncomputable def classicalChromaticPolynomial {V : Type*} [Finite V] (G : SimpleGraph V) :
    Polynomial ℤ :=
  ∑ j ∈ Finset.range (Nat.card V + 1),
    (G.colorPartitionCount j : ℤ) • descPochhammer ℤ j

private lemma finpartition_univ_eq_of_part_eq_aux {V : Type*} [Fintype V] [DecidableEq V]
    {Q₁ Q₂ : Finpartition (Finset.univ : Finset V)} (h : ∀ a : V, Q₁.part a = Q₂.part a) :
    Q₁ = Q₂ := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Q₁.nonempty_of_mem_parts hs
    rw [← Q₁.part_eq_of_mem hs ha, h a]
    exact Q₂.part_mem.mpr (Finset.mem_univ a)
  · obtain ⟨a, ha⟩ := Q₂.nonempty_of_mem_parts hs
    rw [← Q₂.part_eq_of_mem hs ha, ← h a]
    exact Q₁.part_mem.mpr (Finset.mem_univ a)

private noncomputable def coloringEquivSigmaIndep {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.Coloring α ≃
      Σ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)},
        (P.1.parts ↪ α) := by
  classical
  have hIndepKer : ∀ C : G.Coloring α, ∀ S ∈ (Finpartition.ofSetoid (Setoid.ker C)).parts,
      G.IsIndepSet (S : Set V) := by
    intro C S hS x hx y hy _ hadj
    have hy_mem : y ∈ (Finpartition.ofSetoid (Setoid.ker C)).part x := by
      rw [(Finpartition.ofSetoid (Setoid.ker C)).part_eq_of_mem hS hx]; exact hy
    exact C.valid hadj (Finpartition.mem_part_ofSetoid_iff_rel.mp hy_mem)
  let partColor : ∀ C : G.Coloring α, (Finpartition.ofSetoid (Setoid.ker C)).parts ↪ α :=
    fun C ↦
      ⟨fun S ↦ C ((Finpartition.ofSetoid (Setoid.ker C)).nonempty_of_mem_parts S.2).choose, by
        rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
        let P := Finpartition.ofSetoid (Setoid.ker C)
        have hx₁ := (P.nonempty_of_mem_parts hS₁).choose_spec
        have hx₂ := (P.nonempty_of_mem_parts hS₂).choose_spec
        have hx₂_in : (P.nonempty_of_mem_parts hS₂).choose ∈ P.part
            (P.nonempty_of_mem_parts hS₁).choose :=
          Finpartition.mem_part_ofSetoid_iff_rel.mpr heq
        rw [P.part_eq_of_mem hS₁ hx₁] at hx₂_in
        exact Subtype.ext (P.eq_of_mem_parts hS₁ hS₂ hx₂_in hx₂)⟩
  have hpartColor_eq : ∀ (C : G.Coloring α) (S : (Finpartition.ofSetoid (Setoid.ker C)).parts)
      {x : V}, x ∈ S.1 → partColor C S = C x := by
    intro C S x hx
    let P := Finpartition.ofSetoid (Setoid.ker C)
    have hx₀ := (P.nonempty_of_mem_parts S.2).choose_spec
    have hx_mem : x ∈ P.part (P.nonempty_of_mem_parts S.2).choose := by
      rw [P.part_eq_of_mem S.2 hx₀]; exact hx
    exact Finpartition.mem_part_ofSetoid_iff_rel.mp hx_mem
  let mkColoring :
      (Σ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)}, (P.1.parts ↪ α)) → G.Coloring α :=
    fun ⟨P, f⟩ ↦ Coloring.mk
      (fun v ↦ f ⟨P.1.part v, P.1.part_mem.mpr (Finset.mem_univ v)⟩)
      fun {u v} huv heq ↦ by
        have hpeq : P.1.part u = P.1.part v := congrArg Subtype.val (f.injective heq)
        have hu : u ∈ P.1.part u := P.1.mem_part (Finset.mem_univ u)
        have hv : v ∈ P.1.part u := hpeq ▸ P.1.mem_part (Finset.mem_univ v)
        exact P.2 (P.1.part u) (P.1.part_mem.mpr (Finset.mem_univ u)) hu hv huv.ne huv
  have hsigma_eq : ∀ (C : G.Coloring α)
      (Q : {P : Finpartition (Finset.univ : Finset V) //
        ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)})
      (hQ : (⟨Finpartition.ofSetoid (Setoid.ker C), hIndepKer C⟩ :
        {P : Finpartition (Finset.univ : Finset V) //
          ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)}) = Q)
      (g : Q.1.parts ↪ α),
      (∀ (S : Q.1.parts) {x : V}, x ∈ S.1 → g S = C x) →
        (⟨⟨Finpartition.ofSetoid (Setoid.ker C), hIndepKer C⟩, partColor C⟩ :
          Σ P : {P : Finpartition (Finset.univ : Finset V) //
            ∀ S ∈ P.parts, G.IsIndepSet (S : Set V)}, (P.1.parts ↪ α)) = ⟨Q, g⟩ := by
    rintro C _ rfl g hg
    congr 1
    ext S
    obtain ⟨x, hx⟩ := (Finpartition.ofSetoid (Setoid.ker C)).nonempty_of_mem_parts S.2
    exact (hpartColor_eq C S hx).trans (hg S hx).symm
  refine
    { toFun := fun C ↦ ⟨⟨Finpartition.ofSetoid (Setoid.ker C), hIndepKer C⟩, partColor C⟩
      invFun := mkColoring
      left_inv := fun C ↦ by
        ext v
        exact hpartColor_eq C
          ⟨(Finpartition.ofSetoid (Setoid.ker C)).part v,
            (Finpartition.ofSetoid (Setoid.ker C)).part_mem.mpr (Finset.mem_univ v)⟩
          ((Finpartition.ofSetoid (Setoid.ker C)).mem_part (Finset.mem_univ v))
      right_inv := fun ⟨P, f⟩ ↦ by
        let C := mkColoring ⟨P, f⟩
        have hP_eq : Finpartition.ofSetoid (Setoid.ker C) = P.1 := by
          refine finpartition_univ_eq_of_part_eq_aux fun a ↦ ?_
          ext b
          rw [Finpartition.mem_part_ofSetoid_iff_rel]
          change f ⟨P.1.part a, _⟩ = f ⟨P.1.part b, _⟩ ↔ b ∈ P.1.part a
          rw [f.injective.eq_iff, Subtype.ext_iff, eq_comm,
            ← P.1.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)]
        refine hsigma_eq C P (Subtype.ext hP_eq) f fun S {x} hx ↦ ?_
        change f S = f ⟨P.1.part x, _⟩
        congr 1
        exact Subtype.ext (P.1.part_eq_of_mem S.2 hx).symm }

/-- Evaluating `classicalChromaticPolynomial G` at `k : ℕ` counts the proper `k`-colorings of
`G`. -/
theorem eval_classicalChromaticPolynomial {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (classicalChromaticPolynomial G).eval (k : ℤ) = (Nat.card (G.Coloring (Fin k)) : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold classicalChromaticPolynomial
  rw [Polynomial.eval_finsetSum, Nat.card_congr (coloringEquivSigmaIndep (α := Fin k) G)]
  have hcard_sig :
      Nat.card (Σ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ s ∈ P.parts, G.IsIndepSet (s : Set V)}, (P.1.parts ↪ Fin k)) =
      ∑ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ s ∈ P.parts, G.IsIndepSet (s : Set V)}, Fintype.card (P.1.parts ↪ Fin k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hcard_sig]
  let S : Finset (Finpartition (Finset.univ : Finset V)) :=
    Finset.univ.filter fun P ↦ ∀ s ∈ P.parts, G.IsIndepSet (s : Set V)
  have hsum_sigma :
      ∑ P : {P : Finpartition (Finset.univ : Finset V) //
          ∀ s ∈ P.parts, G.IsIndepSet (s : Set V)},
        Fintype.card (P.1.parts ↪ Fin k) =
      ∑ P ∈ S, k.descFactorial P.parts.card := by
    rw [← Finset.sum_subtype S (fun _ ↦ by simp [S])
      (fun P ↦ Fintype.card (P.parts ↪ Fin k))]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  have hmaps : ∀ P ∈ S, P.parts.card ∈ Finset.range (Nat.card V + 1) := by
    intro P _
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.card_eq_fintype_card]
    simpa [Finset.card_univ] using P.card_parts_le_card
  rw [hsum_sigma, ← Finset.sum_fiberwise_of_maps_to hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial]
  have hconst : ∑ P ∈ S with P.parts.card = j, k.descFactorial P.parts.card =
      (S.filter (fun P ↦ P.parts.card = j)).card * k.descFactorial j := by
    calc
      ∑ P ∈ S with P.parts.card = j, k.descFactorial P.parts.card
        = ∑ _P ∈ S with _P.parts.card = j, k.descFactorial j :=
            Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
      _ = (S.filter (fun P ↦ P.parts.card = j)).card * k.descFactorial j := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [hconst, Nat.cast_mul, SimpleGraph.colorPartitionCount_eq_card_finpartition,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  congr 1
  congr 1
  ext P
  simp [S]

/-- Uniqueness of coefficients in the falling-factorial basis `descPochhammer ℤ j`. -/
theorem descPochhammer_coeff_unique {N : ℕ} {c₁ c₂ : ℕ → ℤ}
    (h : ∑ j ∈ Finset.range N, c₁ j • descPochhammer ℤ j =
      ∑ j ∈ Finset.range N, c₂ j • descPochhammer ℤ j) :
    ∀ j < N, c₁ j = c₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind k ih =>
    intro hkN
    have heval := congrArg (fun p : Polynomial ℤ ↦ p.eval (k : ℤ)) h
    simp only [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, descPochhammer_eval_eq_descFactorial] at heval
    have hsplit (c : ℕ → ℤ) :
        ∑ j ∈ Finset.range N, c j * (k.descFactorial j : ℤ) =
          (∑ j ∈ Finset.range k, c j * (k.descFactorial j : ℤ)) +
            c k * (k.factorial : ℤ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hkN.le]
      congr 1
      rw [Finset.sum_eq_single k]
      · rw [Nat.descFactorial_self]
      · intro j hj hjk
        have hkj : k < j := lt_of_le_of_ne (Finset.mem_Ico.mp hj).1 (Ne.symm hjk)
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkj, Nat.cast_zero, mul_zero]
      · intro hkmem
        exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hkN⟩) hkmem
    rw [hsplit c₁, hsplit c₂] at heval
    have hprev : ∑ j ∈ Finset.range k, c₁ j * (k.descFactorial j : ℤ) =
        ∑ j ∈ Finset.range k, c₂ j * (k.descFactorial j : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [ih j hjk (hjk.trans hkN)]
    rw [hprev, add_right_inj] at heval
    have hfac : (k.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact mul_right_cancel₀ hfac heval

end ClassicalChromaticPolynomial

/-! ### 2. Proposition 1: Classical Chromatic Polynomial and Partition Vector of `2`-Trees -/

section TwoTreeClassical

universe u

private lemma natCard_ne_aux {V : Type*} [Finite V] (v : V) :
    Nat.card {x : V | x ≠ v} = Nat.card V - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 := Fintype.card_subtype_compl (fun x : V ↦ x = v)
  simp only [Fintype.card_unique] at h1
  exact h1

private lemma twoTree_classicalChromaticPolynomial_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsTwoTree →
      classicalChromaticPolynomial G = X * (X - 1) * (X - 2) ^ (n - 2)
  | 0, V, _, G, hn, hG => by
    have hge := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
    omega
  | 1, V, _, G, hn, hG => by
    have hge := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
    omega
  | 2, V, _, G, hn, hG => by
    have hge := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
    omega
  | 3, V, _, G, hn, hG => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    have htop : G = ⊤ := by
      rcases SimpleGraph.isKTree_iff.mp ((SimpleGraph.isTwoTree_iff G).mp hG) with
        ⟨_, htop⟩ | ⟨hlt, _⟩
      · exact htop
      · omega
    subst htop
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun k ↦ ?_)
    rw [Set.mem_ofPred_eq, eval_classicalChromaticPolynomial]
    have heqv : (⊤ : SimpleGraph V).Coloring (Fin k) ≃ (V ↪ Fin k) :=
      { toFun := fun C ↦ ⟨⇑C, fun _ _ h ↦ by_contra fun hne ↦ C.valid hne h⟩
        invFun := fun f ↦ Coloring.mk f fun hne ↦ f.injective.ne hne
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_fin, ← Nat.card_eq_fintype_card, hn,
      show 3 - 2 = 1 from rfl, pow_one]
    have hdesc : (k.descFactorial 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
      have h1 := descPochhammer_eval_eq_descFactorial (R := ℤ) k 3
      rw [descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_one] at h1
      simp only [eval_mul, eval_sub, eval_X, eval_natCast] at h1
      exact h1.symm
    rw [hdesc]
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
  | n + 4, V, _, G, hn, hG => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨v, U, hN, hUcard, hUcl, hInd⟩ :=
      ((SimpleGraph.isTwoTree_iff G).mp hG).exists_elim_step (by omega)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hUcard
    have hva : G.Adj v a := (hN a).mpr (Finset.mem_insert_self a {b})
    have hvb : G.Adj v b :=
      (hN b).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have habAdj : G.Adj a b :=
      hUcl (by simp) (by simp) hab
    have hav : a ≠ v := hva.ne.symm
    have hbv : b ≠ v := hvb.ne.symm
    let G' := G.induce {x : V | x ≠ v}
    have hcard' : Nat.card {x : V | x ≠ v} = n + 3 := by
      rw [natCard_ne_aux v, hn]
      omega
    have ih := twoTree_classicalChromaticPolynomial_aux (n + 3) hcard' hInd.isTwoTree
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun k ↦ ?_)
    rw [Set.mem_ofPred_eq, eval_classicalChromaticPolynomial]
    by_cases hk : k ≤ 2
    · have hempty : IsEmpty (G.Coloring (Fin k)) := by
        refine ⟨fun C ↦ ?_⟩
        have h1 : C v ≠ C a := C.valid hva
        have h2 : C v ≠ C b := C.valid hvb
        have h3 : C a ≠ C b := C.valid habAdj
        have hcard3 : ({C v, C a, C b} : Finset (Fin k)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h3]
          simp [h1, h2]
        have hle : ({C v, C a, C b} : Finset (Fin k)).card ≤ Fintype.card (Fin k) :=
          Finset.card_le_univ _
        rw [Fintype.card_fin] at hle
        omega
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
      interval_cases k <;> norm_num
    · let a' : {x : V | x ≠ v} := ⟨a, hav⟩
      let b' : {x : V | x ≠ v} := ⟨b, hbv⟩
      let fibEquiv : G.Coloring (Fin k) ≃
          Σ C' : G'.Coloring (Fin k), {c : Fin k // c ≠ C' a' ∧ c ≠ C' b'} :=
        { toFun := fun C ↦
            ⟨C.comp (Embedding.induce {x : V | x ≠ v}).toHom,
              ⟨C v, C.valid hva, C.valid hvb⟩⟩
          invFun := fun ⟨C', c⟩ ↦
            Coloring.mk (fun x ↦ if hx : x = v then c.1 else C' ⟨x, hx⟩) fun {x y} hxy ↦ by
              by_cases hx : x = v
              · subst hx
                have hy : y ≠ x := hxy.ne.symm
                simp only [↓reduceDIte, hy]
                rcases Finset.mem_insert.mp ((hN y).mp hxy) with rfl | hyb
                · exact c.2.1
                · have hyb' : y = b := Finset.mem_singleton.mp hyb
                  subst hyb'
                  exact c.2.2
              · by_cases hy : y = v
                · subst hy
                  simp only [hx, ↓reduceDIte]
                  rcases Finset.mem_insert.mp ((hN x).mp hxy.symm) with rfl | hxb
                  · exact c.2.1.symm
                  · have hxb' : x = b := Finset.mem_singleton.mp hxb
                    subst hxb'
                    exact c.2.2.symm
                · simp only [hx, hy, ↓reduceDIte]
                  exact C'.valid hxy
          left_inv := fun C ↦ DFunLike.ext _ _ fun x ↦ by
            change (if hx : x = v then C v else C x) = C x
            split_ifs with hx
            · exact congrArg C hx.symm
            · rfl
          right_inv := fun ⟨C', c⟩ ↦ by
            have hsig : ∀ (D : G'.Coloring (Fin k)) (hD : D = C')
                (d : Fin k) (hd : d ≠ D a' ∧ d ≠ D b') (hdc : d = c.1),
                (⟨D, ⟨d, hd⟩⟩ :
                  Σ C' : G'.Coloring (Fin k), {c : Fin k // c ≠ C' a' ∧ c ≠ C' b'}) =
                  ⟨C', c⟩ := by
              rintro _ rfl _ _ hd_eq
              cases c with | mk cv hcv =>
                subst hd_eq
                rfl
            refine hsig _ (DFunLike.ext _ _ fun z ↦ ?_) _ _ ?_
            · rcases z with ⟨x, hx⟩
              have hxv : x ≠ v := hx
              change (if h : x = v then c.1 else C' ⟨x, h⟩) = C' ⟨x, hx⟩
              simp only [hxv, ↓reduceDIte]
            · change (if h : v = v then c.1 else C' ⟨v, h⟩) = c.1
              simp only [↓reduceDIte] }
      have hfib_card : ∀ C' : G'.Coloring (Fin k),
          Fintype.card {c : Fin k // c ≠ C' a' ∧ c ≠ C' b'} = k - 2 := by
        intro C'
        have habC : C' a' ≠ C' b' := C'.valid habAdj
        have heq : Fintype.card {c : Fin k // c ≠ C' a' ∧ c ≠ C' b'} =
            (Finset.univ \ ({C' a', C' b'} : Finset (Fin k))).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun c ↦ ⟨c.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact c.2⟩⟩
              invFun := fun c ↦ ⟨c.1, by
                have h := Finset.mem_sdiff.mp c.2
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
                exact h.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair habC]
      have hcard_col : Nat.card (G.Coloring (Fin k)) =
          Nat.card (G'.Coloring (Fin k)) * (k - 2) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr fibEquiv, Fintype.card_sigma,
          Nat.card_eq_fintype_card]
        simp only [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have heval' := eval_classicalChromaticPolynomial G' k
      rw [ih] at heval'
      rw [hcard_col, Nat.cast_mul, ← heval', Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat]
      have hpow : n + 4 - 2 = (n + 3 - 2) + 1 := by omega
      rw [hpow, pow_succ]
      ring

/-- **Proposition 1, Part 1** (`prop:classical`, `main.tex:125`): under classical proper vertex
coloring, every `2`-tree `G` on `n = Nat.card V` vertices shares the chromatic polynomial
$P_G^{\text{classic}}(X) = X(X - 1)(X - 2)^{n - 2}$. -/
theorem classicalChromaticPolynomial_of_isTwoTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTwoTree) :
    classicalChromaticPolynomial G = X * (X - 1) * (X - 2) ^ (Nat.card V - 2) :=
  twoTree_classicalChromaticPolynomial_aux (Nat.card V) rfl hG

/-- Falling-factorial expansion of $X(X - 1)(X - 2)^m$ in $\mathbb{Z}[X]$:
$X(X - 1)(X - 2)^m = \sum_{j=0}^{m} S(m, j) \cdot X^{(j + 2)}$. -/
theorem poly_twoTree_eq_sum_stirlingSecond_descPochhammer (m : ℕ) :
    X * (X - 1) * (X - 2) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.stirlingSecond j : ℤ) • descPochhammer ℤ (j + 2) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun k ↦ ?_)
  rw [Set.mem_ofPred_eq, Polynomial.eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat,
    Polynomial.smul_eq_C_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  by_cases hk : k < 2
  · have hzero : ∑ j ∈ Finset.range (m + 1),
        (m.stirlingSecond j : ℤ) * ((k.descFactorial (j + 2)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < j + 2), Nat.cast_zero, mul_zero]
    rw [hzero]
    interval_cases k <;> norm_num
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial r m
    have hpowZ : (r : ℤ) ^ m =
        ∑ j ∈ Finset.range (m + 1), (m.stirlingSecond j : ℤ) * (r.descFactorial j : ℤ) := by
      exact_mod_cast hpow
    have hdesc : ∀ j : ℕ,
        ((r + 2).descFactorial (j + 2) : ℤ) =
          ((r + 2 : ℕ) : ℤ) * (((r + 2 : ℕ) : ℤ) - 1) * (r.descFactorial j : ℤ) := by
      intro j
      have hmul := congrArg (fun p : Polynomial ℤ ↦ p.eval ((r + 2 : ℕ) : ℤ))
        (descPochhammer_mul (R := ℤ) 2 j)
      rw [show 2 + j = j + 2 by omega] at hmul
      simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_natCast] at hmul
      have hr : ((r + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
      rw [hr, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
        descPochhammer_eval_eq_descFactorial] at hmul
      have h2 : ((r + 2).descFactorial 2 : ℤ) =
          ((r + 2 : ℕ) : ℤ) * (((r + 2 : ℕ) : ℤ) - 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one]
        push_cast
        ring
      rw [h2] at hmul
      exact hmul.symm
    have hsub2 : ((r + 2 : ℕ) : ℤ) - 2 = (r : ℤ) := by push_cast; ring
    rw [hsub2, hpowZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdesc j]
    ring

/-- **Proposition 1, Part 2 (Sharp Repair)** (`prop:classical`, `main.tex:129–136`): for every
`2`-tree `G` on `n = Nat.card V` vertices (`n ≥ 3`), the classical partition vector satisfies
$r_k^{\text{classic}}(G) = S(n - 2, k - 2)$ for $3 \le k \le n$, and $0$ otherwise. -/
theorem colorPartitionCount_of_isTwoTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTwoTree) (k : ℕ) :
    G.colorPartitionCount k =
      if 3 ≤ k ∧ k ≤ Nat.card V then (Nat.card V - 2).stirlingSecond (k - 2) else 0 := by
  have hn : 3 ≤ Nat.card V := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
  by_cases hkle : k ≤ Nat.card V
  · have hpoly := classicalChromaticPolynomial_of_isTwoTree hG
    rw [poly_twoTree_eq_sum_stirlingSecond_descPochhammer (Nat.card V - 2)] at hpoly
    -- Rewrite RHS as a sum over Finset.range (Nat.card V + 1)
    let c₂ : ℕ → ℤ := fun j ↦
      if 3 ≤ j ∧ j ≤ Nat.card V then ((Nat.card V - 2).stirlingSecond (j - 2) : ℤ) else 0
    have hrhs :
        ∑ j ∈ Finset.range (Nat.card V - 2 + 1),
          ((Nat.card V - 2).stirlingSecond j : ℤ) • descPochhammer ℤ (j + 2) =
        ∑ j ∈ Finset.range (Nat.card V + 1), c₂ j • descPochhammer ℤ j := by
      have hrange : Nat.card V + 1 = 2 + (Nat.card V - 2 + 1) := by omega
      conv_rhs => rw [hrange, Finset.sum_range_add]
      have hlow : ∑ x ∈ Finset.range 2, c₂ x • descPochhammer ℤ x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx2 : x < 2 := Finset.mem_range.mp hx
        simp [c₂, show ¬ (3 ≤ x ∧ x ≤ Nat.card V) by omega]
      rw [hlow, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ Nat.card V - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [add_comm 2 j]
      by_cases hj0 : j = 0
      · subst hj0
        have hS0 : (Nat.card V - 2).stirlingSecond 0 = 0 := by
          obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.card V - 2 ≠ 0)
          rw [hm', Nat.stirlingSecond_succ_zero]
        simp [c₂, hS0]
      · have hcond : 3 ≤ j + 2 ∧ j + 2 ≤ Nat.card V := by omega
        simp [c₂, hcond]
    rw [hrhs] at hpoly
    unfold classicalChromaticPolynomial at hpoly
    have hcoeff := descPochhammer_coeff_unique hpoly k (Nat.lt_succ_of_le hkle)
    dsimp only [c₂] at hcoeff
    by_cases hcond : 3 ≤ k ∧ k ≤ Nat.card V
    · simp only [hcond] at hcoeff ⊢
      exact_mod_cast hcoeff
    · simp only [hcond] at hcoeff ⊢
      exact_mod_cast hcoeff
  · simp only [show ¬ (3 ≤ k ∧ k ≤ Nat.card V) by omega, ↓reduceIte]
    exact G.colorPartitionCount_eq_zero_of_lt (Nat.lt_of_not_ge hkle)

/-- Every `2`-tree has a unique classical `3`-partition ($r_3^{\text{classic}}(G) = 1$). -/
theorem colorPartitionCount_three_of_isTwoTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTwoTree) :
    G.colorPartitionCount 3 = 1 := by
  have hn : 3 ≤ Nat.card V := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
  rw [colorPartitionCount_of_isTwoTree hG 3]
  simp only [le_rfl, hn, and_self, ↓reduceIte]
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.card V - 2 ≠ 0)
  rw [hm', show 3 - 2 = 1 from rfl, Nat.stirlingSecond_one_right]

/-- **Uniformity of Classical Chromatic Polynomials and Partition Vectors** (`prop:classical`,
`main.tex:121–137`): any two `2`-trees on the same number of vertices share identical classical
chromatic polynomials and classical partition vectors. -/
theorem classical_uniformity_of_isTwoTree {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTwoTree) (hH : H.IsTwoTree)
    (hcard : Nat.card V = Nat.card W) :
    classicalChromaticPolynomial G = classicalChromaticPolynomial H ∧
      ∀ k : ℕ, G.colorPartitionCount k = H.colorPartitionCount k := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [classicalChromaticPolynomial_of_isTwoTree hG,
      classicalChromaticPolynomial_of_isTwoTree hH, hcard]
  · rw [colorPartitionCount_of_isTwoTree hG, colorPartitionCount_of_isTwoTree hH, hcard]

/-! ### 3. Counterexamples to the Printed Closed Form in `main.tex:129–134` -/

/-- Counterexample at `n = 3, k = 3` (`K_3`): the literal formula $r_3^{\text{classic}}(n) =
2^{n-2}$ in `main.tex:131` evaluates to `2`, whereas $r_3^{\text{classic}}(K_3) = 1$. -/
theorem prop_classical_k3_counterexample :
    (⊤ : SimpleGraph (Fin 3)).IsTwoTree ∧
      (⊤ : SimpleGraph (Fin 3)).colorPartitionCount 3 = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).colorPartitionCount 3 ≠ 2 ^ (3 - 2) := by
  have h2t : (⊤ : SimpleGraph (Fin 3)).IsTwoTree := SimpleGraph.isTwoTree_top_fin_three
  have h1 : (⊤ : SimpleGraph (Fin 3)).colorPartitionCount 3 = 1 :=
    colorPartitionCount_three_of_isTwoTree h2t
  exact ⟨h2t, h1, by omega⟩

/-- General disproof of $r_3^{\text{classic}}(n) = 2^{n-2}$ (`main.tex:131`): for every `2`-tree
`G` on `n = Nat.card V ≥ 3` vertices, $r_3^{\text{classic}}(G) = 1 \ne 2^{n - 2}$. -/
theorem prop_classical_k3_disproof {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTwoTree) :
    G.colorPartitionCount 3 ≠ 2 ^ (Nat.card V - 2) := by
  have hn : 3 ≤ Nat.card V := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
  rw [colorPartitionCount_three_of_isTwoTree hG]
  have hpow : 2 ≤ 2 ^ (Nat.card V - 2) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (Nat.card V - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Counterexample at `n = 4, k = 4` ($\Theta_4$): the literal formula
$r_k^{\text{classic}}(n) = S(n - 2, k - 3) \cdot 2^{k - 2}$ in `main.tex:132` evaluates to
$S(2, 1) \cdot 2^2 = 4$, whereas $r_4^{\text{classic}}(\Theta_4) = 1$. -/
theorem prop_classical_k4_counterexample :
    (thetaGraph 4).IsTwoTree ∧
      (thetaGraph 4).colorPartitionCount 4 = 1 ∧
      (thetaGraph 4).colorPartitionCount 4 ≠ (4 - 2).stirlingSecond (4 - 3) * 2 ^ (4 - 2) := by
  have h2t : (thetaGraph 4).IsTwoTree := isTwoTree_thetaGraph (by omega)
  have hcard : Nat.card (Bool ⊕ Fin (4 - 2)) = 4 := by
    rw [Nat.card_eq_fintype_card, card_thetaGraph_verts (by omega)]
  have hval : (thetaGraph 4).colorPartitionCount 4 = 1 := by
    rw [colorPartitionCount_of_isTwoTree h2t 4, hcard]
    decide
  refine ⟨h2t, hval, ?_⟩
  rw [hval]
  decide

end TwoTreeClassical

end Papers.arxiv_2512_07120

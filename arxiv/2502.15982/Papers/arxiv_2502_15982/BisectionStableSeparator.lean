module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.ExactVertexBisection

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Bisection Stable Separator and Lemma 5.4 (`arXiv:2502.15982`, Section 5.1)

Formalizes the bisection stable separator problem (`IsBisectionStableSeparator`,
`bisectionStableSeparatorNum`, `BSSInstance`, `encodeBSS`, `bssLanguage`) and its NP-hardness
via the `3n`-clique blowup Karp reduction `evbToBSS` from `exactVertexBisectionLanguage`
(Lemma 5.4).
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section BisectionStableSeparator

variable {V : Type*}

/-- A 4-partition `(A, B, C, D)` of `V` is a *bisection stable separator* of `G` if `|A| = |B|`,
`D` is independent, and there are no edges between any two of `A`, `B`, `D`. -/
def IsBisectionStableSeparator (G : SimpleGraph V) (A B C D : Set V) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
    Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
    A ∪ B ∪ C ∪ D = Set.univ ∧ A.ncard = B.ncard ∧
    (∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v) ∧
    (∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) ∧
    (∀ ⦃u : V⦄, u ∈ B → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) ∧
    (∀ ⦃u : V⦄, u ∈ D → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v)

lemma isBisectionStableSeparator_def (G : SimpleGraph V) (A B C D : Set V) :
    IsBisectionStableSeparator G A B C D =
      (Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
        Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
        A ∪ B ∪ C ∪ D = Set.univ ∧ A.ncard = B.ncard ∧
        (∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v) ∧
        (∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) ∧
        (∀ ⦃u : V⦄, u ∈ B → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) ∧
        (∀ ⦃u : V⦄, u ∈ D → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v)) := by rfl

@[simp, grind =]
lemma isBisectionStableSeparator_iff {G : SimpleGraph V} {A B C D : Set V} :
    IsBisectionStableSeparator G A B C D ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
        Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
        A ∪ B ∪ C ∪ D = Set.univ ∧ A.ncard = B.ncard ∧
        (∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v) ∧
        (∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) ∧
        (∀ ⦃u : V⦄, u ∈ B → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) ∧
        (∀ ⦃u : V⦄, u ∈ D → ∀ ⦃v : V⦄, v ∈ D → ¬ G.Adj u v) := Iff.rfl

theorem IsBisectionStableSeparator.symm {G : SimpleGraph V} {A B C D : Set V}
    (h : IsBisectionStableSeparator G A B C D) : IsBisectionStableSeparator G B A C D := by
  rcases h with ⟨hAB, hAC, hAD, hBC, hBD, hCD, hU, hEq, heAB, heAD, heBD, heDD⟩
  exact ⟨hAB.symm, hBC, hBD, hAC, hAD, hCD, by rw [Set.union_comm B A]; exact hU, hEq.symm,
    fun _ hu _ hv hadj ↦ heAB hv hu hadj.symm, heBD, heAD, heDD⟩

theorem isBisectionStableSeparator_empty_empty_univ_empty (G : SimpleGraph V) :
    IsBisectionStableSeparator G ∅ ∅ Set.univ ∅ := by simp

theorem IsBisectionStableSeparator.ncard_sum_eq [Finite V] {G : SimpleGraph V} {A B C D : Set V}
    (h : IsBisectionStableSeparator G A B C D) :
    A.ncard + B.ncard + C.ncard + D.ncard = Nat.card V := by
  rcases h with ⟨hAB, hAC, hAD, hBC, hBD, hCD, hU, _⟩
  rw [← Set.ncard_union_eq hAB,
    ← Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    ← Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hAD, hBD⟩,
      hCD⟩),
    hU, Set.ncard_univ]

theorem isBisectionStableSeparator_iff_outImage {G : SimpleGraph V} {A B C D : Set V} :
    IsBisectionStableSeparator G A B C D ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
        Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
        A ∪ B ∪ C ∪ D = Set.univ ∧ A.ncard = B.ncard ∧
        G.toDigraph.outImage A ⊆ A ∪ C ∧
        G.toDigraph.outImage B ⊆ B ∪ C ∧
        G.toDigraph.outImage D ⊆ C := by
  constructor
  · rintro ⟨hAB, hAC, hAD, hBC, hBD, hCD, hU, hEq, heAB, heAD, heBD, heDD⟩
    refine ⟨hAB, hAC, hAD, hBC, hBD, hCD, hU, hEq, ?_, ?_, ?_⟩
    · rintro y ⟨x, hx, hadj⟩; have hadj' := (SimpleGraph.toDigraph_adj G x y).mp hadj
      rcases Set.eq_univ_iff_forall.mp hU y with ((h | h) | h) | h
      · exact Or.inl h
      · exact (heAB hx h hadj').elim
      · exact Or.inr h
      · exact (heAD hx h hadj').elim
    · rintro y ⟨x, hx, hadj⟩; have hadj' := (SimpleGraph.toDigraph_adj G x y).mp hadj
      rcases Set.eq_univ_iff_forall.mp hU y with ((h | h) | h) | h
      · exact (heAB h hx hadj'.symm).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (heBD hx h hadj').elim
    · rintro y ⟨x, hx, hadj⟩; have hadj' := (SimpleGraph.toDigraph_adj G x y).mp hadj
      rcases Set.eq_univ_iff_forall.mp hU y with ((h | h) | h) | h
      · exact (heAD h hx hadj'.symm).elim
      · exact (heBD h hx hadj'.symm).elim
      · exact h
      · exact (heDD hx h hadj').elim
  · rintro ⟨hAB, hAC, hAD, hBC, hBD, hCD, hU, hEq, hnA, hnB, hnD⟩
    refine ⟨hAB, hAC, hAD, hBC, hBD, hCD, hU, hEq, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv hadj
      rcases hnA ⟨u, hu, (SimpleGraph.toDigraph_adj G u v).mpr hadj⟩ with hvA | hvC
      · exact Set.disjoint_left.mp hAB hvA hv
      · exact Set.disjoint_left.mp hBC hv hvC
    · intro u hu v hv hadj
      exact Set.disjoint_left.mp hAC hu
        (hnD ⟨v, hv, (SimpleGraph.toDigraph_adj G v u).mpr hadj.symm⟩)
    · intro u hu v hv hadj
      exact Set.disjoint_left.mp hBC hu
        (hnD ⟨v, hv, (SimpleGraph.toDigraph_adj G v u).mpr hadj.symm⟩)
    · intro u hu v hv hadj
      exact Set.disjoint_left.mp hCD (hnD ⟨u, hu, (SimpleGraph.toDigraph_adj G u v).mpr hadj⟩) hv

/-- Minimum value `BSS(G) = min (|C| - |D|)` over all bisection stable separators `(A, B, C, D)`
of `G`. -/
noncomputable def bisectionStableSeparatorNum [Finite V] (G : SimpleGraph V) : ℤ :=
  let _ := Fintype.ofFinite V
  sInf {z : ℤ | ∃ A B C D : Finset V,
    IsBisectionStableSeparator G (A : Set V) (B : Set V) (C : Set V) (D : Set V) ∧
      (C.card : ℤ) - (D.card : ℤ) = z}

lemma bisectionStableSeparatorNum_def [Finite V] (G : SimpleGraph V) :
    bisectionStableSeparatorNum G =
      let _ := Fintype.ofFinite V
      sInf {z : ℤ | ∃ A B C D : Finset V,
        IsBisectionStableSeparator G (A : Set V) (B : Set V) (C : Set V) (D : Set V) ∧
          (C.card : ℤ) - (D.card : ℤ) = z} := by rfl

private lemma bddBelow_bss_set [Finite V] (G : SimpleGraph V) :
    BddBelow {z : ℤ | ∃ A B C D : Finset V,
      IsBisectionStableSeparator G (A : Set V) (B : Set V) (C : Set V) (D : Set V) ∧
        (C.card : ℤ) - (D.card : ℤ) = z} := by
  let _ := Fintype.ofFinite V
  refine ⟨-(Nat.card V : ℤ), ?_⟩
  rintro z ⟨_, _, _, D, _, rfl⟩
  have hD : D.card ≤ Nat.card V := by
    rw [← Set.ncard_coe_finset]
    simpa using Set.ncard_le_ncard (Set.subset_univ (D : Set V)) (Set.toFinite _)
  omega

theorem exists_isBisectionStableSeparator_eq [Finite V] (G : SimpleGraph V) :
    ∃ A B C D : Set V, IsBisectionStableSeparator G A B C D ∧
      (C.ncard : ℤ) - (D.ncard : ℤ) = bisectionStableSeparatorNum G := by
  let _ := Fintype.ofFinite V
  have hne : {z : ℤ | ∃ A B C D : Finset V,
      IsBisectionStableSeparator G (A : Set V) (B : Set V) (C : Set V) (D : Set V) ∧
        (C.card : ℤ) - (D.card : ℤ) = z}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, ∅, ∅, Finset.univ, ∅, by simp, by simp⟩
  obtain ⟨A, B, C, D, hsep, hcard⟩ := Int.csInf_mem hne (bddBelow_bss_set G)
  exact ⟨(A : Set V), (B : Set V), (C : Set V), (D : Set V), hsep,
    by rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hcard]; rfl⟩

theorem IsBisectionStableSeparator.bisectionStableSeparatorNum_le [Finite V] {G : SimpleGraph V}
    {A B C D : Set V} (h : IsBisectionStableSeparator G A B C D) :
    bisectionStableSeparatorNum G ≤ (C.ncard : ℤ) - (D.ncard : ℤ) := by
  let _ := Fintype.ofFinite V
  have hc : ∀ S : Set V, ((Set.toFinite S).toFinset).card = S.ncard := fun S ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  refine csInf_le (bddBelow_bss_set G) ⟨(Set.toFinite A).toFinset, (Set.toFinite B).toFinset,
    (Set.toFinite C).toFinset, (Set.toFinite D).toFinset,
    by simpa [Set.Finite.coe_toFinset] using h, ?_⟩
  rw [hc C, hc D]

theorem bisectionStableSeparatorNum_le_iff [Finite V] (G : SimpleGraph V) (z : ℤ) :
    bisectionStableSeparatorNum G ≤ z ↔
      ∃ A B C D : Set V, IsBisectionStableSeparator G A B C D ∧
        (C.ncard : ℤ) - (D.ncard : ℤ) ≤ z := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨_, _, _, _, hsep, hCD⟩ ↦ hsep.bisectionStableSeparatorNum_le.trans hCD⟩
  obtain ⟨A, B, C, D, hsep, hCD⟩ := exists_isBisectionStableSeparator_eq G
  exact ⟨A, B, C, D, hsep, hCD.symm ▸ hle⟩

end BisectionStableSeparator

section BSSReduction

/-- Instance `(G, k)` of the bisection stable separator decision problem `BSS(G) ≤ k`. -/
abbrev BSSInstance : Type := SimpleGraph.FinGraph × ℤ

/-- Sign-magnitude unary encoding of `z : ℤ` (`decide (0 ≤ z)` and `unaryUnit z.natAbs`). -/
noncomputable def encodeIntUnary (z : ℤ) : List (Bool ⊕ Unit) :=
  encodeProdList encodeBool unaryUnit (decide (0 ≤ z), z.natAbs)

lemma encodeIntUnary_def (z : ℤ) :
    encodeIntUnary z = encodeProdList encodeBool unaryUnit (decide (0 ≤ z), z.natAbs) := by rfl

theorem encodeIntUnary_injective : Function.Injective encodeIntUnary := fun z₁ z₂ h ↦ by
  have hb : Function.Injective encodeBool := fun a b hab ↦ by
    cases a <;> cases b <;> simp [encodeBool] at hab <;> rfl
  have hu : Function.Injective unaryUnit := fun a b hab ↦ by
    simpa [length_unaryUnit] using congrArg List.length hab
  have hp := encodeProdList_inj hb hu h
  have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp; dsimp at h1 h2
  by_cases hz₁ : 0 ≤ z₁ <;> by_cases hz₂ : 0 ≤ z₂ <;> simp [hz₁, hz₂] at h1 <;> omega

/-- Polynomial-time canonical encoding of `BSSInstance`. -/
noncomputable def encodeBSS : BSSInstance → List (Bool ⊕ (Bool ⊕ Unit)) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeIntUnary

lemma encodeBSS_def (I : BSSInstance) :
    encodeBSS I = encodeProdList SimpleGraph.encodeFinGraph encodeIntUnary I := by rfl

lemma encodeBSS_apply (G : SimpleGraph.FinGraph) (k : ℤ) :
    encodeBSS (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (encodeIntUnary k).map Sum.inr :=
  encodeProdList_apply _ _ G k

theorem encodeBSS_injective : Function.Injective encodeBSS :=
  encodeProdList_inj SimpleGraph.encodeFinGraph_injective encodeIntUnary_injective

/-- Decision language `{(G, k) | bisectionStableSeparatorNum G ≤ k}`. -/
def bssLanguage : Set BSSInstance := {I | bisectionStableSeparatorNum I.1.2 ≤ I.2}

lemma bssLanguage_def :
    bssLanguage = {I : BSSInstance | bisectionStableSeparatorNum I.1.2 ≤ I.2} := by rfl

@[simp, grind =]
lemma mem_bssLanguage_iff {I : BSSInstance} :
    I ∈ bssLanguage ↔ bisectionStableSeparatorNum I.1.2 ≤ I.2 := Iff.rfl

theorem mem_bssLanguage_iff_exists {I : BSSInstance} :
    I ∈ bssLanguage ↔
      ∃ A B C D : Set (Fin I.1.1),
        IsBisectionStableSeparator I.1.2 A B C D ∧ (C.ncard : ℤ) - (D.ncard : ℤ) ≤ I.2 :=
  bisectionStableSeparatorNum_le_iff I.1.2 I.2

/-- Karp reduction from `exactVertexBisectionLanguage` to `bssLanguage` via `3n`-clique blowup. -/
def evbToBSS (I : VertexBisectionInstance) : BSSInstance :=
  (⟨I.1.1 * (3 * I.1.1), cliqueBlowup I.1.2 (3 * I.1.1)⟩, (I.2 : ℤ) * (3 * I.1.1))

theorem evbToBSS_no_isolated {I : VertexBisectionInstance} (hn : 1 ≤ I.1.1)
    (x : Fin (evbToBSS I).1.1) : ∃ y, (evbToBSS I).1.2.Adj x y :=
  cliqueBlowup_no_isolated I.1.2 (by omega) x

private lemma bss_of_compl {V : Type*} {G : SimpleGraph V} {A B D : Set V}
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D) (hEq : A.ncard = B.ncard)
    (heAB : ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ B → ¬ G.Adj u v)
    (heAD : ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ D → ¬ G.Adj u v)
    (heBD : ∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ D → ¬ G.Adj u v)
    (heDD : ∀ ⦃u⦄, u ∈ D → ∀ ⦃v⦄, v ∈ D → ¬ G.Adj u v) :
    IsBisectionStableSeparator G A B (A ∪ B ∪ D)ᶜ D :=
  ⟨hAB, disjoint_compl_right.mono_left (Set.subset_union_left.trans Set.subset_union_left),
    hAD, disjoint_compl_right.mono_left (Set.subset_union_right.trans Set.subset_union_left),
    hBD, disjoint_compl_left.mono_right Set.subset_union_right,
    (by ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto),
    hEq, heAB, heAD, heBD, heDD⟩

theorem evbToBSS_mem_iff (I : VertexBisectionInstance) :
    evbToBSS I ∈ bssLanguage ↔ I ∈ exactVertexBisectionLanguage := by
  classical
  rcases I with ⟨⟨n, G⟩, k⟩
  rw [mem_bssLanguage_iff_exists, mem_exactVertexBisectionLanguage_iff_exists]
  dsimp only [evbToBSS]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · constructor <;> intro _
    · exact ⟨∅, ∅, ∅, isExactVertexBisection_iff.mpr ⟨by simp, by simp, by simp,
        by ext x; exact x.elim0, rfl, fun _ h ↦ h.elim⟩, by simp⟩
    · exact ⟨∅, ∅, ∅, ∅, ⟨by simp, by simp, by simp, by simp, by simp, by simp,
        by ext x; exact x.elim0, rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
        fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩, by simp⟩
  let M : ℕ := 3 * n
  have hM_pos : 0 < M := by dsimp [M]; omega
  let G' := cliqueBlowup G M
  let blk (x : Fin (n * M)) : Fin n := ⟨x.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ x.2)⟩
  let block (v : Fin n) : Set (Fin (n * M)) := {x | blk x = v}
  let f : Fin n × Fin M → Fin (n * M) := fun q ↦ ⟨q.1.1 * M + q.2.1, by nlinarith [q.1.2, q.2.2]⟩
  have hf_div : ∀ q : Fin n × Fin M, (f q).1 / M = q.1.1 := fun ⟨v, r⟩ ↦ by
    dsimp [f]; rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt r.2, add_zero]
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hv := congrArg Fin.val h
    have hq : q₁.1 = q₂.1 := Fin.ext (by rw [← hf_div q₁, ← hf_div q₂, hv])
    exact Prod.ext hq (Fin.ext (by dsimp [f] at hv; rw [hq] at hv; omega))
  let lift (S : Set (Fin n)) : Set (Fin (n * M)) := f '' (S ×ˢ Set.univ)
  have hlift_card : ∀ S : Set (Fin n), (lift S).ncard = M * S.ncard := fun S ↦ by
    dsimp only [lift]; rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_prod, Set.ncard_univ,
      Nat.card_fin, mul_comm]
  have hlift_mem : ∀ {S : Set (Fin n)} {x : Fin (n * M)}, x ∈ lift S ↔ blk x ∈ S := fun {S x} ↦ by
    refine ⟨fun ⟨q, hq, hqx⟩ ↦ by simpa [blk, Fin.ext_iff, hf_div q, ← hqx] using hq.1,
      fun hx ↦ ⟨(blk x, ⟨x.1 % M, Nat.mod_lt _ hM_pos⟩), ⟨hx, trivial⟩, Fin.ext ?_⟩⟩
    have := Nat.div_add_mod x.1 M; rw [mul_comm] at this; dsimp [f, blk]; omega
  have hblock_card : ∀ v : Fin n, (block v).ncard = M := fun v ↦ by
    rw [show block v = lift {v} by ext x; simp [block, hlift_mem], hlift_card,
      Set.ncard_singleton, mul_one]
  have hblock_adj : ∀ {v : Fin n} {x y : Fin (n * M)},
      x ∈ block v → y ∈ block v → x ≠ y → G'.Adj x y := fun hx hy hne ↦
    (cliqueBlowup_adj_iff G M _ _).mpr
      ⟨hne, Or.inl ((congrArg Fin.val hx).trans (congrArg Fin.val hy).symm)⟩
  have hblock_ext : ∀ {v : Fin n} {x₁ x₂ y : Fin (n * M)},
      x₁ ∈ block v → x₂ ∈ block v → y ∉ block v → G'.Adj x₁ y → G'.Adj x₂ y := by
    intro v x₁ x₂ y hx₁ hx₂ hy hadjG
    rcases (cliqueBlowup_adj_iff G M x₁ y).mp hadjG with ⟨_, hdiv | hadj⟩
    · exact (hy (Fin.ext (hdiv.symm.trans (congrArg Fin.val hx₁)))).elim
    · refine (cliqueBlowup_adj_iff G M x₂ y).mpr ⟨fun h ↦ hy (h ▸ hx₂), Or.inr ?_⟩
      have e1 : (⟨x₁.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ x₁.2)⟩ : Fin n) = v := hx₁
      have e2 : (⟨x₂.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ x₂.2)⟩ : Fin n) = v := hx₂
      simpa [e1, e2] using hadj
  constructor
  · rintro ⟨A₀, B₀, C₀, D₀, hsep₀, hCD₀⟩
    let Part (S' C' : Set (Fin (n * M))) : Set (Fin n) :=
      {v | (block v ∩ S').Nonempty ∧ (block v ∩ C').Nonempty}
    let pot (A' B' C' : Set (Fin (n * M))) : ℕ :=
      (2 * n + 1) * C'.ncard + ((Part A' C').ncard + (Part B' C').ncard)
    let P (m : ℕ) : Prop := ∃ A' B' C' D' : Set (Fin (n * M)),
      IsBisectionStableSeparator G' A' B' C' D' ∧
        (C'.ncard : ℤ) - (D'.ncard : ℤ) ≤ (k : ℤ) * M ∧ pot A' B' C' = m
    have hexP : ∃ m, P m := ⟨pot A₀ B₀ C₀, A₀, B₀, C₀, D₀, hsep₀, hCD₀, rfl⟩
    let m₀ := Nat.find hexP
    obtain ⟨A₁, B₁, C₁, D₁, hsep₁, hCD₁, hm₁⟩ := Nat.find_spec hexP
    have hmin : ∀ {A' B' C' D'}, IsBisectionStableSeparator G' A' B' C' D' →
        (C'.ncard : ℤ) - (D'.ncard : ℤ) ≤ (k : ℤ) * M → m₀ ≤ pot A' B' C' :=
      fun hs hcd ↦ Nat.find_min' hexP ⟨_, _, _, _, hs, hcd, rfl⟩
    have clique_excl : ∀ {A' B' C' D'} (hs : IsBisectionStableSeparator G' A' B' C' D')
        (v : Fin n), ((block v ∩ A').Nonempty → Disjoint (block v) B' ∧
          Disjoint (block v) D' ∧ block v ⊆ A' ∪ C') ∧
        ((block v ∩ B').Nonempty → Disjoint (block v) A' ∧
          Disjoint (block v) D' ∧ block v ⊆ B' ∪ C') := by
      have side : ∀ {S' T' C' D' : Set (Fin (n * M))} (v : Fin n), Disjoint S' T' →
          Disjoint S' D' → S' ∪ T' ∪ C' ∪ D' = Set.univ →
          (∀ ⦃a⦄, a ∈ S' → ∀ ⦃b⦄, b ∈ T' → ¬ G'.Adj a b) →
          (∀ ⦃a⦄, a ∈ S' → ∀ ⦃d⦄, d ∈ D' → ¬ G'.Adj a d) →
          (block v ∩ S').Nonempty →
          Disjoint (block v) T' ∧ Disjoint (block v) D' ∧ block v ⊆ S' ∪ C' := by
        rintro S' T' C' D' v hST hSD hU heST heSD ⟨u, hu, huS⟩
        have hdT : Disjoint (block v) T' := Set.disjoint_left.mpr fun x hx hxT ↦ by
          by_cases hxu : u = x
          · exact Set.disjoint_left.mp hST huS (hxu ▸ hxT)
          · exact heST huS hxT (hblock_adj hu hx hxu)
        have hdD : Disjoint (block v) D' := Set.disjoint_left.mpr fun x hx hxD ↦ by
          by_cases hxu : u = x
          · exact Set.disjoint_left.mp hSD huS (hxu ▸ hxD)
          · exact heSD huS hxD (hblock_adj hu hx hxu)
        refine ⟨hdT, hdD, fun x hx ↦ ?_⟩
        rcases Set.eq_univ_iff_forall.mp hU x with ((h | h) | h) | h
        · exact Or.inl h
        · exact (Set.disjoint_left.mp hdT hx h).elim
        · exact Or.inr h
        · exact (Set.disjoint_left.mp hdD hx h).elim
      rintro A' B' C' D' ⟨hAB, _, hAD, _, hBD, _, hU, _, heAB, heAD, heBD, _⟩ v
      exact ⟨side v hAB hAD hU heAB heAD, side v hAB.symm hBD
        (by rw [Set.union_comm B' A']; exact hU) (fun _ ha _ hb h ↦ heAB hb ha h.symm) heBD⟩
    have hnot_both : ¬ ((Part A₁ C₁).Nonempty ∧ (Part B₁ C₁).Nonempty) := by
      rintro ⟨⟨v, ⟨a, ha_blk, haA⟩, ⟨x, hx_blk, hxC⟩⟩,
        ⟨w, ⟨b, hb_blk, hbB⟩, ⟨y, hy_blk, hyC⟩⟩⟩
      have hsep₁' := hsep₁
      rcases hsep₁' with ⟨hAB1, hAC1, hAD1, hBC1, hBD1, hCD1, hU1, hEq1, heAB1, heAD1, heBD1, heDD1⟩
      have hvw : v ≠ w := by
        rintro rfl
        exact Set.disjoint_left.mp ((clique_excl hsep₁ v).1 ⟨a, ha_blk, haA⟩).1 hb_blk hbB
      have hxy : x ≠ y := fun h ↦ hvw (hx_blk.symm.trans (h ▸ hy_blk))
      have hx_not_B : ∀ u ∈ B₁, ¬ G'.Adj x u := fun u hu h ↦ heAB1 haA hu
        (hblock_ext hx_blk ha_blk (fun q ↦ Set.disjoint_left.mp
          ((clique_excl hsep₁ v).1 ⟨a, ha_blk, haA⟩).1 q hu) h)
      have hx_not_D : ∀ u ∈ D₁, ¬ G'.Adj x u := fun u hu h ↦ heAD1 haA hu
        (hblock_ext hx_blk ha_blk (fun q ↦ Set.disjoint_left.mp
          ((clique_excl hsep₁ v).1 ⟨a, ha_blk, haA⟩).2.1 q hu) h)
      have hy_not_A : ∀ u ∈ A₁, ¬ G'.Adj u y := fun u hu h ↦ heAB1 hu hbB
        (hblock_ext hy_blk hb_blk (fun q ↦ Set.disjoint_left.mp
          ((clique_excl hsep₁ w).2 ⟨b, hb_blk, hbB⟩).1 q hu) h.symm).symm
      have hy_not_D : ∀ u ∈ D₁, ¬ G'.Adj y u := fun u hu h ↦ heBD1 hbB hu
        (hblock_ext hy_blk hb_blk (fun q ↦ Set.disjoint_left.mp
          ((clique_excl hsep₁ w).2 ⟨b, hb_blk, hbB⟩).2.1 q hu) h)
      have hno_xy : ¬ G'.Adj x y := fun hadj ↦ hx_not_B b hbB
        (hblock_ext hy_blk hb_blk (fun q ↦ hvw (hx_blk.symm.trans q)) hadj.symm).symm
      let A₂ := insert x A₁; let B₂ := insert y B₁; let C₂ := (A₂ ∪ B₂ ∪ D₁)ᶜ
      have hxA : x ∉ A₁ := fun h ↦ Set.disjoint_left.mp hAC1 h hxC
      have hyB : y ∉ B₁ := fun h ↦ Set.disjoint_left.mp hBC1 h hyC
      have hsep₂ : IsBisectionStableSeparator G' A₂ B₂ C₂ D₁ := bss_of_compl
        (Set.disjoint_insert_left.mpr
          ⟨by rintro (rfl | h) <;> [exact hxy rfl; exact Set.disjoint_left.mp hBC1 h hxC],
           Set.disjoint_insert_right.mpr ⟨fun h ↦ Set.disjoint_left.mp hAC1 h hyC, hAB1⟩⟩)
        (Set.disjoint_insert_left.mpr ⟨fun h ↦ Set.disjoint_left.mp hCD1 hxC h, hAD1⟩)
        (Set.disjoint_insert_left.mpr ⟨fun h ↦ Set.disjoint_left.mp hCD1 hyC h, hBD1⟩)
        (by rw [Set.ncard_insert_of_notMem hxA, Set.ncard_insert_of_notMem hyB, hEq1])
        (by rintro u (rfl | hu) z (rfl | hz) h
            · exact hno_xy h
            · exact hx_not_B z hz h
            · exact hy_not_A u hu h
            · exact heAB1 hu hz h)
        (by rintro u (rfl | hu) z hz h <;> [exact hx_not_D z hz h; exact heAD1 hu hz h])
        (by rintro u (rfl | hu) z hz h <;> [exact hy_not_D z hz h; exact heBD1 hu hz h]) heDD1
      have hC₂_card : C₂.ncard + 2 = C₁.ncard := by
        have s1 := hsep₁.ncard_sum_eq; have s2 := hsep₂.ncard_sum_eq
        rw [Set.ncard_insert_of_notMem hxA, Set.ncard_insert_of_notMem hyB] at s2; omega
      have hpartA_le : (Part A₂ C₂).ncard ≤ n := by
        simpa [Nat.card_fin] using
          Set.ncard_le_ncard (Set.subset_univ (Part A₂ C₂)) (Set.toFinite _)
      have hpartB_le : (Part B₂ C₂).ncard ≤ n := by
        simpa [Nat.card_fin] using
          Set.ncard_le_ncard (Set.subset_univ (Part B₂ C₂)) (Set.toFinite _)
      have hle_m := hmin hsep₂ (by omega)
      have hmul : (2 * n + 1) * C₁.ncard = (2 * n + 1) * C₂.ncard + 2 * (2 * n + 1) := by
        rw [← hC₂_card, Nat.mul_add, mul_comm (2 * n + 1) 2]
      dsimp only [pot] at hle_m hm₁; omega
    have hsym_wlog : ∃ A' B' C' D' : Set (Fin (n * M)),
        IsBisectionStableSeparator G' A' B' C' D' ∧
          (C'.ncard : ℤ) - (D'.ncard : ℤ) ≤ (k : ℤ) * M ∧
          pot A' B' C' = m₀ ∧ Part A' C' = ∅ := by
      by_cases hA : (Part A₁ C₁).Nonempty
      · exact ⟨B₁, A₁, C₁, D₁, hsep₁.symm, hCD₁,
          by dsimp [pot]; rw [add_comm (Part B₁ C₁).ncard]; exact hm₁,
          Set.not_nonempty_iff_eq_empty.mp fun h ↦ hnot_both ⟨hA, h⟩⟩
      · exact ⟨A₁, B₁, C₁, D₁, hsep₁, hCD₁, hm₁, Set.not_nonempty_iff_eq_empty.mp hA⟩
    obtain ⟨A₂, B₂, C₂, D₂, hsep₂, hCD₂, hm₂, hpartA₂⟩ := hsym_wlog
    have hA₂_blocks : ∀ v : Fin n, (block v ∩ A₂).Nonempty → block v ⊆ A₂ := fun v hv x hx ↦ by
      rcases (clique_excl hsep₂ v).1 hv |>.2.2 hx with hA | hC
      · exact hA
      · exfalso; have hmem : v ∈ Part A₂ C₂ := ⟨hv, ⟨x, hx, hC⟩⟩; rw [hpartA₂] at hmem; exact hmem
    have hA₂_eq : A₂ = lift {v : Fin n | block v ⊆ A₂} := by
      ext x; rw [hlift_mem]; exact ⟨fun hx ↦ hA₂_blocks _ ⟨x, rfl, hx⟩, fun hv ↦ hv rfl⟩
    have hpartB₂_le1 : (Part B₂ C₂).ncard ≤ 1 := by
      by_contra hgt
      obtain ⟨v, w, hv, hw, hvw⟩ :=
        (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega : 1 < (Part B₂ C₂).ncard)
      have hsep₂' := hsep₂
      rcases hsep₂' with ⟨hAB2, hAC2, hAD2, hBC2, hBD2, hCD2, hU2, hEq2, heAB2, heAD2, heBD2, heDD2⟩
      let t := min (block w ∩ C₂).ncard (block v ∩ B₂).ncard
      obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := subset_card_eq_of_le
        (min_le_left (block w ∩ C₂).ncard (block v ∩ B₂).ncard)
      obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := subset_card_eq_of_le
        (min_le_right (block w ∩ C₂).ncard (block v ∩ B₂).ncard)
      let B₃ := (B₂ \ S₂) ∪ S₁; let C₃ := (A₂ ∪ B₃ ∪ D₂)ᶜ
      have hB₂_sub : S₂ ⊆ B₂ := hS₂_sub.trans Set.inter_subset_right
      have hC₂_sub : S₁ ⊆ C₂ := hS₁_sub.trans Set.inter_subset_right
      have hB₃_card : B₃.ncard = B₂.ncard := by
        dsimp only [B₃]
        rw [Set.ncard_union_eq ((hBC2.mono_left Set.sdiff_subset).mono_right hC₂_sub),
          Set.ncard_sdiff hB₂_sub, hS₂_card, hS₁_card]
        have hle := hS₂_card ▸ Set.ncard_le_ncard hB₂_sub (Set.toFinite B₂); omega
      obtain ⟨bw, hbw_blk, hbw_B⟩ := hw.1
      have hsep₃ : IsBisectionStableSeparator G' A₂ B₃ C₃ D₂ := bss_of_compl
        (Set.disjoint_union_right.mpr
          ⟨hAB2.mono_right Set.sdiff_subset, hAC2.mono_right hC₂_sub⟩)
        hAD2
        (Set.disjoint_union_left.mpr
          ⟨hBD2.mono_left Set.sdiff_subset, hCD2.mono_left hC₂_sub⟩)
        (by rw [hB₃_card, hEq2])
        (by rintro u hu x (⟨hxB, -⟩ | hxS1) h
            · exact heAB2 hu hxB h
            · exact heAB2 hu hbw_B (hblock_ext (hS₁_sub hxS1).1 hbw_blk
                (fun q ↦ Set.disjoint_left.mp ((clique_excl hsep₂ w).2 hw.1).1 q hu) h.symm).symm)
        heAD2
        (by rintro x (⟨hxB, -⟩ | hxS1) u hu h
            · exact heBD2 hxB hu h
            · exact heBD2 hbw_B hu (hblock_ext (hS₁_sub hxS1).1 hbw_blk
                (fun q ↦ Set.disjoint_left.mp ((clique_excl hsep₂ w).2 hw.1).2.1 q hu) h))
        heDD2
      have hC₃_card : C₃.ncard = C₂.ncard := by
        have s2 := hsep₂.ncard_sum_eq; have s3 := hsep₃.ncard_sum_eq; rw [hB₃_card] at s3; omega
      have hC₃_sub : C₃ ⊆ (C₂ \ S₁) ∪ S₂ := fun y hy ↦ by
        rcases Set.eq_univ_iff_forall.mp hU2 y with ((h | h) | h) | h
        · exact (hy (Or.inl (Or.inl h))).elim
        · by_cases hs : y ∈ S₂
          · exact Or.inr hs
          · exact (hy (Or.inl (Or.inr (Or.inl ⟨h, hs⟩)))).elim
        · exact Or.inl ⟨h, fun hs ↦ hy (Or.inl (Or.inr (Or.inr hs)))⟩
        · exact (hy (Or.inr h)).elim
      have hpartA₃ : Part A₂ C₃ = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp fun ⟨u, huA, x, hx_blk, hxC3⟩ ↦
          Set.disjoint_left.mp hsep₃.2.1 (hA₂_blocks u huA hx_blk) hxC3
      have hpartB₃_sub : Part B₃ C₃ ⊆ Part B₂ C₂ := by
        rintro u ⟨⟨x, hx_blk, hxB3⟩, ⟨y, hy_blk, hyC3⟩⟩
        refine ⟨hxB3.elim (fun h ↦ ⟨x, hx_blk, h.1⟩)
            (fun h ↦ (hx_blk.symm.trans (hS₁_sub h).1) ▸ hw.1),
          (hC₃_sub hyC3).elim (fun h ↦ ⟨y, hy_blk, h.1⟩)
            (fun h ↦ (hy_blk.symm.trans (hS₂_sub h).1) ▸ hv.2)⟩
      have hpartB₃_ssub : Part B₃ C₃ ⊂ Part B₂ C₂ := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨hpartB₃_sub, fun heq ↦ ?_⟩
        rcases le_total (block w ∩ C₂).ncard (block v ∩ B₂).ncard with hle | hle
        · have hS₁_eq : S₁ = block w ∩ C₂ := Set.eq_of_subset_of_ncard_le hS₁_sub
            (by rw [hS₁_card, min_eq_left hle]) (Set.toFinite _)
          obtain ⟨x, hx_blk, hxC3⟩ := (heq ▸ hw).2
          rcases hC₃_sub hxC3 with ⟨hxC2, hxnS1⟩ | hxS2
          · exact hxnS1 (hS₁_eq ▸ ⟨hx_blk, hxC2⟩)
          · exact hvw ((hS₂_sub hxS2).1.symm.trans hx_blk)
        · have hS₂_eq : S₂ = block v ∩ B₂ := Set.eq_of_subset_of_ncard_le hS₂_sub
            (by rw [hS₂_card, min_eq_right hle]) (Set.toFinite _)
          obtain ⟨x, hx_blk, ⟨hxB2, hxnS2⟩ | hxS1⟩ := (heq ▸ hv).1
          · exact hxnS2 (hS₂_eq ▸ ⟨hx_blk, hxB2⟩)
          · exact hvw (hx_blk.symm.trans (hS₁_sub hxS1).1)
      have hlt_part := Set.ncard_lt_ncard hpartB₃_ssub (Set.toFinite _)
      have hle_m := hmin hsep₃ (by rw [hC₃_card]; exact hCD₂)
      dsimp only [pot] at hle_m hm₂
      rw [hC₃_card, hpartA₃, Set.ncard_empty] at hle_m
      rw [hpartA₂, Set.ncard_empty] at hm₂
      omega
    have hpartB₂ : Part B₂ C₂ = ∅ := by
      by_contra hne
      have hcard1 : (Part B₂ C₂).ncard = 1 := by
        have hpos := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr hne)
        omega
      obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp hcard1
      have hv₀_mem : v₀ ∈ Part B₂ C₂ := by rw [hv₀]; exact Set.mem_singleton _
      let Bfull : Set (Fin n) := {u | block u ⊆ B₂}
      have hB_diff : B₂ \ (block v₀ ∩ B₂) = lift Bfull := by
        ext x; rw [Set.mem_sdiff, hlift_mem]; constructor
        · rintro ⟨hx, hxn⟩ y hy
          have hne_u : blk x ≠ v₀ := fun h ↦ hxn ⟨h, hx⟩
          rcases (clique_excl hsep₂ (blk x)).2 ⟨x, rfl, hx⟩ |>.2.2 hy with hB | hC
          · exact hB
          · exfalso; have hmem : blk x ∈ Part B₂ C₂ := ⟨⟨x, rfl, hx⟩, ⟨y, hy, hC⟩⟩
            rw [hv₀, Set.mem_singleton_iff] at hmem; exact hne_u hmem
        · intro hx; refine ⟨hx rfl, fun ⟨hv, _⟩ ↦ ?_⟩
          obtain ⟨y, hy_blk, hyC⟩ := hv₀_mem.2
          exact Set.disjoint_left.mp hsep₂.2.2.2.1 (hx (hv ▸ hy_blk)) hyC
      have hB_card : B₂.ncard = M * Bfull.ncard + (block v₀ ∩ B₂).ncard := by
        have hsd := Set.ncard_sdiff (Set.inter_subset_right : block v₀ ∩ B₂ ⊆ B₂)
        rw [hB_diff, hlift_card] at hsd
        have hle :=
          Set.ncard_le_ncard (Set.inter_subset_right : block v₀ ∩ B₂ ⊆ B₂) (Set.toFinite _)
        omega
      have hpos_B : 0 < (block v₀ ∩ B₂).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hv₀_mem.1
      have hpos_C : 0 < (block v₀ ∩ C₂).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hv₀_mem.2
      have hBC_sum : (block v₀ ∩ B₂).ncard + (block v₀ ∩ C₂).ncard = M := by
        rw [← Set.ncard_union_eq
          (hsep₂.2.2.2.1.mono Set.inter_subset_right Set.inter_subset_right)]
        have hun : (block v₀ ∩ B₂) ∪ (block v₀ ∩ C₂) = block v₀ :=
          Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
            fun x hx ↦ ((clique_excl hsep₂ v₀).2 hv₀_mem.1 |>.2.2 hx).elim
              (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
        rw [hun, hblock_card]
      have hEq_mod := hsep₂.2.2.2.2.2.2.2.1
      rw [hA₂_eq, hlift_card, hB_card] at hEq_mod
      have hmod := congrArg (· % M) hEq_mod
      rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hB₂_blocks : ∀ v : Fin n, (block v ∩ B₂).Nonempty → block v ⊆ B₂ := fun v hv x hx ↦ by
      rcases (clique_excl hsep₂ v).2 hv |>.2.2 hx with hB | hC
      · exact hB
      · exfalso; have : v ∈ Part B₂ C₂ := ⟨hv, ⟨x, hx, hC⟩⟩; rw [hpartB₂] at this; exact this
    have hB₂_eq : B₂ = lift {v : Fin n | block v ⊆ B₂} := by
      ext x; rw [hlift_mem]; exact ⟨fun hx ↦ hB₂_blocks _ ⟨x, rfl, hx⟩, fun hv ↦ hv rfl⟩
    let A : Set (Fin n) := {v | block v ⊆ A₂}; let B : Set (Fin n) := {v | block v ⊆ B₂}
    let C : Set (Fin n) := (A ∪ B)ᶜ
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
      obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite (block v))).mp (by rw [hblock_card]; omega)
      exact Set.disjoint_left.mp hsep₂.1 (hvA hx) (hvB hx)
    have hAB_eq : A.ncard = B.ncard := Nat.eq_of_mul_eq_mul_left hM_pos (by
      rw [← hlift_card A, ← hlift_card B, ← hA₂_eq, ← hB₂_eq, hsep₂.2.2.2.2.2.2.2.1])
    have hnoedge : ∀ ⦃u : Fin n⦄, u ∈ A → ∀ ⦃v : Fin n⦄, v ∈ B → ¬ G.Adj u v :=
      fun u hu v hv huv ↦ by
        obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite (block u))).mp (by rw [hblock_card]; omega)
        obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite (block v))).mp (by rw [hblock_card]; omega)
        exact hsep₂.2.2.2.2.2.2.2.2.1 (hu hx) (hv hy) ((cliqueBlowup_adj_iff G M x y).mpr
          ⟨fun h ↦ Set.disjoint_left.mp hsep₂.1 (hu hx) (h ▸ hv hy),
            Or.inr (by have : G.Adj (blk x) (blk y) := by rw [hx, hy]; exact huv
                       exact this)⟩)
    have hD₂_le : D₂.ncard ≤ n := by
      have hinj : Set.InjOn blk D₂ := fun x₁ hx₁ x₂ hx₂ h ↦ by
        by_contra hne
        exact hsep₂.2.2.2.2.2.2.2.2.2.2.2 hx₁ hx₂
          ((cliqueBlowup_adj_iff G M x₁ x₂).mpr ⟨hne, Or.inl (congrArg Fin.val h)⟩)
      simpa [Set.ncard_univ, Nat.card_fin] using
        Set.ncard_le_ncard_of_injOn blk (fun _ _ ↦ Set.mem_univ _) hinj (Set.toFinite _)
    have hC_lift_sub : lift C ⊆ C₂ ∪ D₂ := fun x hx ↦ by
      rw [hlift_mem] at hx
      rcases Set.eq_univ_iff_forall.mp hsep₂.2.2.2.2.2.2.1 x with ((hA | hB) | hC') | hD'
      · exact (hx (Or.inl (hA₂_blocks (blk x) ⟨x, rfl, hA⟩))).elim
      · exact (hx (Or.inr (hB₂_blocks (blk x) ⟨x, rfl, hB⟩))).elim
      · exact Or.inl hC'
      · exact Or.inr hD'
    have hC_mul_le : M * C.ncard ≤ C₂.ncard + D₂.ncard :=
      (hlift_card C ▸ Set.ncard_le_ncard hC_lift_sub (Set.toFinite _)).trans
        (Set.ncard_union_le _ _)
    have hC_le : C.ncard ≤ k := by
      have h1 : (M : ℤ) * C.ncard ≤ (k : ℤ) * M + 2 * n := by omega
      have h3 : M * C.ncard < M * (k + 1) := by dsimp [M] at h1 ⊢; nlinarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h3)
    exact ⟨A, B, C, isExactVertexBisection_iff.mpr
      ⟨hAB, disjoint_compl_right.mono_left Set.subset_union_left,
      disjoint_compl_right.mono_left Set.subset_union_right, Set.union_compl_self _,
      hAB_eq, hnoedge⟩, hC_le⟩
  · rintro ⟨A, B, C, hsep, hC⟩
    rcases isExactVertexBisection_iff.mp hsep with ⟨hAB, hAC, hBC, hU, hEq, hno⟩
    refine ⟨lift A, lift B, lift C, ∅, ⟨Set.disjoint_left.mpr fun x hA hB ↦
      Set.disjoint_left.mp hAB (hlift_mem.mp hA) (hlift_mem.mp hB),
      Set.disjoint_left.mpr fun x hA hC ↦
        Set.disjoint_left.mp hAC (hlift_mem.mp hA) (hlift_mem.mp hC),
      disjoint_bot_right,
      Set.disjoint_left.mpr fun x hB hC ↦
        Set.disjoint_left.mp hBC (hlift_mem.mp hB) (hlift_mem.mp hC),
      disjoint_bot_right, disjoint_bot_right, ?_,
      by rw [hlift_card A, hlift_card B, hEq], ?_,
      fun _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim, fun _ h ↦ h.elim⟩, ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_empty_iff_false, or_false, Set.mem_univ, iff_true,
        hlift_mem]; simpa using Set.eq_univ_iff_forall.mp hU (blk x)
    · intro x hx y hy hadjG
      rcases (cliqueBlowup_adj_iff G M x y).mp hadjG with ⟨_, hdiv | hadj⟩
      · have : blk x = blk y := Fin.ext hdiv
        exact Set.disjoint_left.mp hAB (hlift_mem.mp hx) (this ▸ hlift_mem.mp hy)
      · exact hno (hlift_mem.mp hx) (hlift_mem.mp hy) hadj
    · rw [hlift_card C, Set.ncard_empty, Nat.cast_zero, sub_zero, Nat.cast_mul,
        mul_comm (M : ℤ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

/-- `evbToBSS` is computable in polynomial time from `encodeVertexBisection` to `encodeBSS`. -/
theorem computableInPolyTime_evbToBSS :
    ComputableInPolyTime encodeVertexBisection encodeBSS evbToBSS := by
  let enc2 := encodeProdList (encodeProdList encodeVertexBisection unaryUnit) unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hnI := computableInPolyTime_numVertices_vertexBisection
  have hMI := pmul (pconst 3) hnI
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (VertexBisectionInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp (computableInPolyTime_graph_vertexBisection.comp hbits0)
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (VertexBisectionInstance × ℕ) × ℕ ↦ q.1.1.1.1) := (pfst.comp pfst).comp hnI
  have hM2 := pmul (pconst 3) hn2
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (VertexBisectionInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hadjG := pgetD hbits2 (padd (pmul (pdiv hu2 hM2) hn2) (pdiv psnd hM2))
  have hedge := (peq hu2 psnd).not.and ((peq (pdiv hu2 hM2) (pdiv psnd hM2)).or hadjG)
  have hGOut : ComputableInPolyTime encodeVertexBisection SimpleGraph.encodeFinGraph
      (fun I ↦ (evbToBSS I).1) := by
    refine polyTime_finGraph (pmul hnI hMI) hedge fun I ↦ ?_
    rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range _ _ _ fun u ↦ map_finRange_eq_range _ _ _ fun v ↦ ?_
    classical
    dsimp only [evbToBSS] at u v ⊢
    rcases Nat.eq_zero_or_pos I.1.1 with hI0 | hIpos
    · have hu := u.2; simp [hI0] at hu
    have hbit := encodeFinGraph_getD_entry I.1
      ⟨u.1 / (3 * I.1.1), Nat.div_lt_of_lt_mul (mul_comm I.1.1 (3 * I.1.1) ▸ u.2)⟩
      ⟨v.1 / (3 * I.1.1), Nat.div_lt_of_lt_mul (mul_comm I.1.1 (3 * I.1.1) ▸ v.2)⟩
    change (SimpleGraph.encodeFinGraph I.1).getD
      ((u.1 / (3 * I.1.1)) * I.1.1 + v.1 / (3 * I.1.1)) false = _ at hbit
    rw [hbit]; apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
  have htgt : ComputableInPolyTime encodeVertexBisection encodeIntUnary
      (fun I ↦ (evbToBSS I).2) :=
    polyTime_reencode_out (eb₁ := encodeProdList encodeBool unaryUnit)
      ((pconst (eb := encodeBool) true).prodMk
        (pmul computableInPolyTime_target_vertexBisection hMI))
      fun I ↦ by
        rw [encodeIntUnary_def]; dsimp only [evbToBSS]
        have hnonneg : (0 : ℤ) ≤ (I.2 : ℤ) * (3 * I.1.1) := by positivity
        have hnat : ((I.2 : ℤ) * (3 * I.1.1)).natAbs = I.2 * (3 * I.1.1) := by
          exact_mod_cast Int.natAbs_mul (I.2 : ℤ) ((3 * I.1.1 : ℕ) : ℤ)
        simp [hnonneg, hnat]
  exact polyTime_reencode_out (hGOut.prodMk htgt) fun I ↦ by rw [encodeBSS_def]

theorem polyTimeManyOneReducible_evb_bss :
    PolyTimeManyOneReducible encodeVertexBisection encodeBSS
      exactVertexBisectionLanguage bssLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨evbToBSS, computableInPolyTime_evbToBSS, fun I ↦ (evbToBSS_mem_iff I).symm⟩

theorem bssLanguage_isNPHard : IsNPHard encodeBSS bssLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_evb.trans polyTimeManyOneReducible_evb_bss)

end BSSReduction

end Papers.arxiv_2502_15982

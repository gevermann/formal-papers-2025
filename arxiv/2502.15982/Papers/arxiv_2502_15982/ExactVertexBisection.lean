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

public import Papers.arxiv_2502_15982.PolyHelpers
public import PaperLib.Computability.Complexity.VertexBisection.Defs
public import PaperLib.Computability.Complexity.VertexBisection.NPComplete

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.IndependentSet
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Exact Vertex Bisection and Lemma 5.2 (`arXiv:2502.15982`, Section 5.1)

Formalizes the exact vertex bisection problem (`IsExactVertexBisection`,
`exactVertexBisectionNum`, `exactVertexBisectionLanguage`), the two-query reduction identity
`vertexBisectionNum G = min (exactVertexBisectionNum G) (exactVertexBisectionNum
(addIsolatedVertex G))`, and the polynomial-time many-one reduction proving NP-hardness of
`exactVertexBisectionLanguage` (Lemma 5.2).
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section ExactVertexBisection

variable {V : Type*}

/-- A tripartition `(A, B, C)` of `V` is an *exact vertex bisection* of `G` if `A`, `B`, `C`
are pairwise disjoint with union `Set.univ`, satisfy `|A| = |B|`, and have no edge joining
`A` to `B`. -/
def IsExactVertexBisection (G : SimpleGraph V) (A B C : Set V) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
    A.ncard = B.ncard ∧ ∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v

lemma isExactVertexBisection_def (G : SimpleGraph V) (A B C : Set V) :
    IsExactVertexBisection G A B C =
      (Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        A.ncard = B.ncard ∧ ∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v) := by rfl

@[simp, grind =]
lemma isExactVertexBisection_iff {G : SimpleGraph V} {A B C : Set V} :
    IsExactVertexBisection G A B C ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        A.ncard = B.ncard ∧ ∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v := Iff.rfl

theorem IsExactVertexBisection.symm {G : SimpleGraph V} {A B C : Set V}
    (h : IsExactVertexBisection G A B C) : IsExactVertexBisection G B A C :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Set.union_comm B A]; exact h.2.2.2.1, h.2.2.2.2.1.symm,
    fun _ hu _ hv hadj ↦ h.2.2.2.2.2 hv hu hadj.symm⟩

theorem IsExactVertexBisection.isBalancedVertexSeparator {G : SimpleGraph V} {A B C : Set V}
    (h : IsExactVertexBisection G A B C) : G.IsBalancedVertexSeparator A B C := by
  have hEq := h.2.2.2.2.1
  exact SimpleGraph.isBalancedVertexSeparator_iff.mpr
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega, by omega, h.2.2.2.2.2⟩

theorem isExactVertexBisection_empty_empty_univ (G : SimpleGraph V) :
    IsExactVertexBisection G ∅ ∅ Set.univ := by simp

theorem IsExactVertexBisection.ncard_sum_eq [Finite V] {G : SimpleGraph V} {A B C : Set V}
    (h : IsExactVertexBisection G A B C) : A.ncard + B.ncard + C.ncard = Nat.card V :=
  h.isBalancedVertexSeparator.ncard_sum_eq

/-- Minimum separator size `EVB(G)` over all exact vertex bisections `(A, B, C)` of `G`. -/
noncomputable def exactVertexBisectionNum [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ := Fintype.ofFinite V
  sInf {k : ℕ | ∃ A B C : Finset V,
    IsExactVertexBisection G (A : Set V) (B : Set V) (C : Set V) ∧
      A.card + B.card + C.card = (Finset.univ : Finset V).card ∧ C.card = k}

lemma exactVertexBisectionNum_def [Finite V] (G : SimpleGraph V) :
    exactVertexBisectionNum G =
      let _ := Fintype.ofFinite V
      sInf {k : ℕ | ∃ A B C : Finset V,
        IsExactVertexBisection G (A : Set V) (B : Set V) (C : Set V) ∧
          A.card + B.card + C.card = (Finset.univ : Finset V).card ∧ C.card = k} := by rfl

theorem exists_isExactVertexBisection_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ A B C : Set V, IsExactVertexBisection G A B C ∧ C.ncard = exactVertexBisectionNum G := by
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ A B C : Finset V,
      IsExactVertexBisection G (A : Set V) (B : Set V) (C : Set V) ∧
        A.card + B.card + C.card = (Finset.univ : Finset V).card ∧ C.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, ∅, ∅, Finset.univ, by simp, by simp, rfl⟩
  obtain ⟨A, B, C, hsep, -, hcard⟩ := Nat.sInf_mem hne
  exact ⟨(A : Set V), (B : Set V), (C : Set V), hsep, (Set.ncard_coe_finset C).trans hcard⟩

theorem IsExactVertexBisection.exactVertexBisectionNum_le [Finite V] {G : SimpleGraph V}
    {A B C : Set V} (h : IsExactVertexBisection G A B C) :
    exactVertexBisectionNum G ≤ C.ncard := by
  let _ := Fintype.ofFinite V
  have hc : ∀ S : Set V, ((Set.toFinite S).toFinset).card = S.ncard := fun S ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  refine Nat.sInf_le ⟨(Set.toFinite A).toFinset, (Set.toFinite B).toFinset,
    (Set.toFinite C).toFinset, by simpa [Set.Finite.coe_toFinset] using h, ?_, hc C⟩
  rw [hc A, hc B, hc C, h.ncard_sum_eq, Finset.card_univ, Nat.card_eq_fintype_card]

theorem exactVertexBisectionNum_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    exactVertexBisectionNum G ≤ k ↔
      ∃ A B C : Set V, IsExactVertexBisection G A B C ∧ C.ncard ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, _, _, hsep, hCk⟩ ↦ hsep.exactVertexBisectionNum_le.trans hCk⟩
  obtain ⟨A, B, C, hsep, hC⟩ := exists_isExactVertexBisection_ncard_eq G
  exact ⟨A, B, C, hsep, hC.symm ▸ hle⟩

theorem vertexBisectionNum_le_exactVertexBisectionNum [Finite V] (G : SimpleGraph V) :
    G.vertexBisectionNum ≤ exactVertexBisectionNum G := by
  obtain ⟨A, B, C, hsep, hC⟩ := exists_isExactVertexBisection_ncard_eq G
  exact hC ▸ hsep.isBalancedVertexSeparator.vertexBisectionNum_le

/-- Graph obtained from `G` by adjoining one isolated vertex `none : Option V`. -/
def addIsolatedVertex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> first | exact h | exact G.loopless.irrefl _ h⟩

@[simp] lemma addIsolatedVertex_adj_some (G : SimpleGraph V) (u v : V) :
    (addIsolatedVertex G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl
@[simp] lemma addIsolatedVertex_adj_none_left (G : SimpleGraph V) (x : Option V) :
    ¬ (addIsolatedVertex G).Adj none x := by cases x <;> exact not_false
@[simp] lemma addIsolatedVertex_adj_none_right (G : SimpleGraph V) (x : Option V) :
    ¬ (addIsolatedVertex G).Adj x none := by cases x <;> exact not_false

private lemma exactVertexBisection_addIsolatedVertex_of_succ [Finite V] {G : SimpleGraph V}
    {A B C : Set V} (h : G.IsBalancedVertexSeparator A B C) (hAB : A.ncard = B.ncard + 1) :
    exactVertexBisectionNum (addIsolatedVertex G) ≤ C.ncard := by
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := SimpleGraph.isBalancedVertexSeparator_iff.mp h
  have hnin : ∀ S : Set V, none ∉ some '' S := fun _ ⟨_, _, h0⟩ ↦ by cases h0
  have hinj := Option.some_injective V
  have hsep' : IsExactVertexBisection (addIsolatedVertex G)
      (some '' A) (insert none (some '' B)) (some '' C) := by
    refine ⟨(Set.disjoint_insert_right).mpr ⟨hnin A, Set.disjoint_image_of_injective hinj h1⟩,
      Set.disjoint_image_of_injective hinj h2,
      (Set.disjoint_insert_left).mpr ⟨hnin C, Set.disjoint_image_of_injective hinj h3⟩,
      ?_, ?_, ?_⟩
    · ext x; rcases x with _ | v
      · simp
      · rcases Set.eq_univ_iff_forall.mp h4 v with (hv | hv) | hv <;> simp [hv]
    · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_insert_of_notMem (hnin B),
        Set.ncard_image_of_injective _ hinj, hAB]
    · rintro _ ⟨u, hu, rfl⟩ _ (rfl | ⟨v, hv, rfl⟩) <;> [simp; simpa using h7 hu hv]
  exact hsep'.exactVertexBisectionNum_le.trans_eq (Set.ncard_image_of_injective _ hinj)

/-- **Lemma 5.2 (two-query identity)**: `vertexBisectionNum G` equals the minimum of
`exactVertexBisectionNum G` and `exactVertexBisectionNum (addIsolatedVertex G)`. -/
theorem vertexBisectionNum_eq_min_exactVertexBisectionNum [Finite V] (G : SimpleGraph V) :
    G.vertexBisectionNum =
      min (exactVertexBisectionNum G) (exactVertexBisectionNum (addIsolatedVertex G)) := by
  refine le_antisymm (le_min (vertexBisectionNum_le_exactVertexBisectionNum G) ?_) ?_
  · obtain ⟨A', B', C', hsep', hC'⟩ :=
      exists_isExactVertexBisection_ncard_eq (addIsolatedVertex G)
    have hcard_pre : ∀ S : Set (Option V), (some ⁻¹' S).ncard = (S \ {none}).ncard := fun S ↦ by
      rw [← Set.ncard_image_of_injective (some ⁻¹' S) (Option.some_injective V)]
      congr 1; ext x; rcases x with _ | v <;> simp
    have hdiff : ∀ S : Set (Option V),
        (none ∈ S → (some ⁻¹' S).ncard + 1 = S.ncard) ∧
        (none ∉ S → (some ⁻¹' S).ncard = S.ncard) := fun S ↦ by
      rw [hcard_pre]
      exact ⟨fun h ↦ Set.ncard_sdiff_singleton_add_one h (Set.toFinite S),
        fun h ↦ by rw [Set.sdiff_singleton_eq_self h]⟩
    have hnone_mem : none ∈ A' ∨ none ∈ B' ∨ none ∈ C' := by
      have h := Set.eq_univ_iff_forall.mp hsep'.2.2.2.1 none
      simp only [Set.mem_union] at h; tauto
    have hbal : (some ⁻¹' A').ncard ≤ (some ⁻¹' B').ncard + 1 ∧
        (some ⁻¹' B').ncard ≤ (some ⁻¹' A').ncard + 1 := by
      have hAB := hsep'.2.2.2.2.1
      rcases hnone_mem with hA | hB | hC
      · have := (hdiff A').1 hA; have := (hdiff B').2 (Set.disjoint_left.mp hsep'.1 hA); omega
      · have := (hdiff A').2 (Set.disjoint_right.mp hsep'.1 hB); have := (hdiff B').1 hB; omega
      · have := (hdiff A').2 (Set.disjoint_right.mp hsep'.2.1 hC)
        have := (hdiff B').2 (Set.disjoint_right.mp hsep'.2.2.1 hC); omega
    have hsep : G.IsBalancedVertexSeparator (some ⁻¹' A') (some ⁻¹' B') (some ⁻¹' C') := by
      refine SimpleGraph.isBalancedVertexSeparator_iff.mpr
        ⟨hsep'.1.preimage some, hsep'.2.1.preimage some, hsep'.2.2.1.preimage some, ?_,
        hbal.1, hbal.2, fun u hu v hv hadj ↦ hsep'.2.2.2.2.2 hu hv hadj⟩
      ext v; simpa using Set.eq_univ_iff_forall.mp hsep'.2.2.2.1 (some v)
    exact hsep.vertexBisectionNum_le.trans
      ((hcard_pre C' ▸ Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite C')).trans_eq hC')
  · obtain ⟨A, B, C, hsep, hC⟩ := G.exists_isBalancedVertexSeparator_ncard_eq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := SimpleGraph.isBalancedVertexSeparator_iff.mp hsep
    rw [← hC]
    rcases Nat.lt_trichotomy A.ncard B.ncard with hlt | hEq | hgt
    · exact min_le_of_right_le
        (exactVertexBisection_addIsolatedVertex_of_succ hsep.symm (by omega))
    · exact min_le_of_left_le (IsExactVertexBisection.exactVertexBisectionNum_le
        ⟨h1, h2, h3, h4, hEq, h7⟩)
    · exact min_le_of_right_le (exactVertexBisection_addIsolatedVertex_of_succ hsep (by omega))

/-- Exact vertex bisection decision language `{(⟨n, G⟩, k) | exactVertexBisectionNum G ≤ k}`. -/
def exactVertexBisectionLanguage : Set VertexBisectionInstance :=
  {I | exactVertexBisectionNum I.1.2 ≤ I.2}

lemma exactVertexBisectionLanguage_def :
    exactVertexBisectionLanguage =
      {I : VertexBisectionInstance | exactVertexBisectionNum I.1.2 ≤ I.2} := by rfl

@[simp, grind =]
lemma mem_exactVertexBisectionLanguage_iff {I : VertexBisectionInstance} :
    I ∈ exactVertexBisectionLanguage ↔ exactVertexBisectionNum I.1.2 ≤ I.2 := Iff.rfl

theorem mem_exactVertexBisectionLanguage_iff_exists {I : VertexBisectionInstance} :
    I ∈ exactVertexBisectionLanguage ↔
      ∃ A B C : Set (Fin I.1.1), IsExactVertexBisection I.1.2 A B C ∧ C.ncard ≤ I.2 :=
  exactVertexBisectionNum_le_iff I.1.2 I.2

/-- Clique blowup graph on `Fin (n * M)` obtained by replacing each vertex `v : Fin n` with a
clique `H_v` of size `M` and fully connecting `H_u` and `H_v` whenever `G.Adj u v`. -/
def cliqueBlowup {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ) : SimpleGraph (Fin (n * M)) where
  Adj x y := x ≠ y ∧
    (x.1 / M = y.1 / M ∨
      G.Adj ⟨x.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ x.2)⟩
            ⟨y.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ y.2)⟩)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun h2 ↦ Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma cliqueBlowup_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ) (x y : Fin (n * M)) :
    (cliqueBlowup G M).Adj x y ↔ x ≠ y ∧
      (x.1 / M = y.1 / M ∨
        G.Adj ⟨x.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ x.2)⟩
              ⟨y.1 / M, Nat.div_lt_of_lt_mul (mul_comm n M ▸ y.2)⟩) := Iff.rfl

theorem cliqueBlowup_no_isolated {n M : ℕ} (G : SimpleGraph (Fin n)) (hM : 2 ≤ M)
    (x : Fin (n * M)) : ∃ y : Fin (n * M), (cliqueBlowup G M).Adj x y := by
  have hM_pos : 0 < M := by omega
  let q := x.1 / M
  have hq : q < n := Nat.div_lt_of_lt_mul (mul_comm n M ▸ x.2)
  let r' := if x.1 % M = 0 then 1 else 0
  have hr' : r' < M := by dsimp [r']; split_ifs <;> omega
  let y : Fin (n * M) := ⟨q * M + r', by calc q * M + r' < q * M + M := by omega
    _ = (q + 1) * M := by ring
    _ ≤ n * M := Nat.mul_le_mul_right M hq⟩
  have hx_eq : x.1 = q * M + x.1 % M := by
    have := Nat.div_add_mod x.1 M; rw [mul_comm] at this; dsimp [q]; omega
  refine ⟨y, fun h ↦ ?_, Or.inl ?_⟩
  · have := congrArg Fin.val h; dsimp [y, r'] at this; split_ifs at this <;> omega
  · dsimp [y]; rw [mul_comm q M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr', add_zero]

private def addIsolatedVertexFin {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin (n + 1)) where
  Adj x y := ∃ (hx : x.1 < n) (hy : y.1 < n), G.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩

/-- Karp reduction from `vertexBisectionLanguage` to `exactVertexBisectionLanguage`, mapping
`(⟨n, G⟩, k)` to `(⟨n * 2 + 1, addIsolatedVertexFin (cliqueBlowup G 2)⟩, 2 * k + 1)`. -/
def vbToExactVertexBisection (I : VertexBisectionInstance) : VertexBisectionInstance :=
  (⟨I.1.1 * 2 + 1, addIsolatedVertexFin (cliqueBlowup I.1.2 2)⟩, 2 * I.2 + 1)

theorem vbToExactVertexBisection_mem_iff (I : VertexBisectionInstance) :
    vbToExactVertexBisection I ∈ exactVertexBisectionLanguage ↔ I ∈ vertexBisectionLanguage := by
  classical
  rcases I with ⟨⟨n, G⟩, k⟩
  rw [mem_exactVertexBisectionLanguage_iff_exists, mem_vertexBisectionLanguage_iff_exists]
  dsimp only [vbToExactVertexBisection]
  let H := addIsolatedVertexFin (cliqueBlowup G 2)
  let iso : Fin (n * 2 + 1) := ⟨n * 2, Nat.lt_succ_self _⟩
  let pairMap : Fin n × Bool → Fin (n * 2 + 1) := fun q ↦
    ⟨q.1.1 * 2 + q.2.toNat, by cases q.2 <;> simp⟩
  have hpm_lt : ∀ w (b : Bool), (pairMap (w, b)).1 < n * 2 := fun w b ↦ by
    cases b <;> simp [pairMap]; omega
  have hpm_div : ∀ w (b : Bool), (pairMap (w, b)).1 / 2 = w.1 := fun w b ↦ by
    cases b <;> simp [pairMap]; omega
  have hpm_inj : Function.Injective pairMap := fun ⟨u, bu⟩ ⟨v, bv⟩ h ↦ by
    have hv := congrArg Fin.val h
    cases bu <;> cases bv <;> simp [pairMap] at hv <;>
      first | exact Prod.ext (Fin.ext (by omega)) rfl | omega
  have hpm_iso : ∀ q, pairMap q ≠ iso := fun ⟨v, b⟩ h ↦ by
    have := hpm_lt v b; have hv := congrArg Fin.val h; dsimp [iso] at hv; omega
  have hno_iso_adj : ∀ x, ¬ H.Adj iso x := fun x ⟨hx, _⟩ ↦ by dsimp [iso] at hx; omega
  have hp_adj : ∀ v : Fin n, H.Adj (pairMap (v, false)) (pairMap (v, true)) := fun v ↦
    ⟨hpm_lt v false, hpm_lt v true, fun h ↦ by
      have := congrArg Fin.val h; simp [pairMap] at this,
      Or.inl ((hpm_div v false).trans (hpm_div v true).symm)⟩
  let lift (S : Set (Fin n)) : Set (Fin (n * 2 + 1)) := pairMap '' (S ×ˢ Set.univ)
  have hlift_card : ∀ S : Set (Fin n), (lift S).ncard = 2 * S.ncard := fun S ↦ by
    dsimp only [lift]; rw [Set.ncard_image_of_injective _ hpm_inj, Set.ncard_prod, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  have hlift_no_iso : ∀ S : Set (Fin n), iso ∉ lift S := fun S ⟨q, _, hq⟩ ↦ hpm_iso q hq
  have hlift_disj : ∀ {S T : Set (Fin n)}, Disjoint S T → Disjoint (lift S) (lift T) :=
    fun hST ↦ Set.disjoint_image_of_injective hpm_inj (Set.disjoint_left.mpr fun q h1 h2 ↦
      Set.disjoint_left.mp hST h1.1 h2.1)
  have hlift_univ : lift Set.univ = {iso}ᶜ := by
    ext x; simp only [lift, Set.mem_image, Set.mem_prod, Set.mem_univ, and_self, true_and,
      Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨q, hq⟩ ↦ hq ▸ hpm_iso q, fun hx ↦ ?_⟩
    have hxlt : x.1 < n * 2 := by
      have := x.2; have hne : x.1 ≠ n * 2 := fun h ↦ hx (Fin.ext h); omega
    rcases Nat.mod_two_eq_zero_or_one x.1 with hm | hm
    · exact ⟨(⟨x.1 / 2, by omega⟩, false), Fin.ext (by simp [pairMap]; omega)⟩
    · exact ⟨(⟨x.1 / 2, by omega⟩, true), Fin.ext (by simp [pairMap]; omega)⟩
  have hlift_noedge : ∀ {S T : Set (Fin n)}, Disjoint S T →
      (∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ T → ¬ G.Adj u v) →
      ∀ ⦃x⦄, x ∈ lift S → ∀ ⦃y⦄, y ∈ lift T → ¬ H.Adj x y := by
    rintro S T hST hE x ⟨⟨u, bu⟩, hu, rfl⟩ y ⟨⟨v, bv⟩, hv, rfl⟩ ⟨hx, hy, _, hdiv | hadj⟩
    · have huv : v = u := Fin.ext (by dsimp at hdiv; rw [← hpm_div u bu, ← hpm_div v bv, hdiv])
      exact Set.disjoint_left.mp hST hu.1 (huv ▸ hv.1)
    · have hu' : (⟨(pairMap (u, bu)).1 / 2, Nat.div_lt_of_lt_mul (mul_comm n 2 ▸ hx)⟩ :
          Fin n) = u := Fin.ext (hpm_div u bu)
      have hv' : (⟨(pairMap (v, bv)).1 / 2, Nat.div_lt_of_lt_mul (mul_comm n 2 ▸ hy)⟩ :
          Fin n) = v := Fin.ext (hpm_div v bv)
      rw [hu', hv'] at hadj; exact hE hu.1 hv.1 hadj
  constructor
  · rintro ⟨A', B', C', hsep', hC'⟩
    let A : Set (Fin n) := {v | ∃ b : Bool, pairMap (v, b) ∈ A'}
    let B : Set (Fin n) := {v | ∃ b : Bool, pairMap (v, b) ∈ B'}
    let C : Set (Fin n) := (A ∪ B)ᶜ
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun v ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ by
      cases b₁ <;> cases b₂
      · exact Set.disjoint_left.mp hsep'.1 hb₁ hb₂
      · exact hsep'.2.2.2.2.2 hb₁ hb₂ (hp_adj v)
      · exact hsep'.2.2.2.2.2 hb₁ hb₂ (hp_adj v).symm
      · exact Set.disjoint_left.mp hsep'.1 hb₁ hb₂
    have hnoedge : ∀ ⦃u : Fin n⦄, u ∈ A → ∀ ⦃v : Fin n⦄, v ∈ B → ¬ G.Adj u v := by
      rintro u ⟨b₁, hb₁⟩ v ⟨b₂, hb₂⟩ huv
      have hne : u ≠ v := fun h ↦ Set.disjoint_left.mp hAB ⟨b₁, hb₁⟩ (h ▸ ⟨b₂, hb₂⟩)
      refine hsep'.2.2.2.2.2 hb₁ hb₂
        ⟨hpm_lt u b₁, hpm_lt v b₂, fun h ↦ hne (Fin.ext ?_), Or.inr ?_⟩
      · have hv := congrArg Fin.val h; dsimp at hv
        have h1 := hpm_div u b₁; have h2 := hpm_div v b₂; omega
      · convert huv using 1 <;> exact Fin.ext (hpm_div _ _)
    have hsub_lift : ∀ S' : Set (Fin (n * 2 + 1)), ∀ S : Set (Fin n),
        (∀ v b, pairMap (v, b) ∈ S' → v ∈ S) → (S' \ {iso}).ncard ≤ 2 * S.ncard := by
      intro S' S hS; rw [← hlift_card S]
      refine Set.ncard_le_ncard (fun x ⟨hxS, hxiso⟩ ↦ ?_) (Set.toFinite _)
      obtain ⟨⟨v, b⟩, -, hq⟩ : x ∈ lift Set.univ := hlift_univ ▸ hxiso
      exact ⟨(v, b), ⟨hS v b (hq ▸ hxS), trivial⟩, hq⟩
    have hA_le := hsub_lift A' A fun v b h ↦ ⟨b, h⟩
    have hB_le := hsub_lift B' B fun v b h ↦ ⟨b, h⟩
    have hC_ge : 2 * C.ncard ≤ (C' \ {iso}).ncard := by
      rw [← hlift_card C]; refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨⟨v, b⟩, ⟨hvC, -⟩, rfl⟩
      refine ⟨?_, hpm_iso (v, b)⟩
      rcases Set.eq_univ_iff_forall.mp hsep'.2.2.2.1 (pairMap (v, b)) with (hA | hB) | hC
      · exact (hvC (Or.inl ⟨b, hA⟩)).elim
      · exact (hvC (Or.inr ⟨b, hB⟩)).elim
      · exact hC
    have hsum' := hsep'.ncard_sum_eq; rw [Nat.card_fin] at hsum'
    have hsum_G : A.ncard + B.ncard + C.ncard = n := by
      rw [← Set.ncard_union_eq hAB,
        ← Set.ncard_union_eq (disjoint_compl_right : Disjoint (A ∪ B) C),
        Set.union_compl_self, Set.ncard_univ, Nat.card_fin]
    have hpair_diff : ∀ S : Set (Fin (n * 2 + 1)),
        (iso ∈ S → (S \ {iso}).ncard + 1 = S.ncard) ∧
        (iso ∉ S → (S \ {iso}).ncard = S.ncard) := fun S ↦
      ⟨fun h ↦ Set.ncard_sdiff_singleton_add_one h (Set.toFinite S),
       fun h ↦ by rw [Set.sdiff_singleton_eq_self h]⟩
    have hiso_mem : iso ∈ A' ∨ iso ∈ B' ∨ iso ∈ C' := by
      have h := Set.eq_univ_iff_forall.mp hsep'.2.2.2.1 iso; simp only [Set.mem_union] at h; tauto
    have hC_bound : C.ncard + (A.ncard - B.ncard - 1) ≤ k ∧
        C.ncard + (B.ncard - A.ncard - 1) ≤ k := by
      have hAB' := hsep'.2.2.2.2.1
      rcases hiso_mem with hA | hB | hC
      · have := (hpair_diff A').1 hA; have := (hpair_diff B').2 (Set.disjoint_left.mp hsep'.1 hA)
        have := (hpair_diff C').2 (Set.disjoint_left.mp hsep'.2.1 hA); omega
      · have := (hpair_diff A').2 (Set.disjoint_right.mp hsep'.1 hB); have := (hpair_diff B').1 hB
        have := (hpair_diff C').2 (Set.disjoint_left.mp hsep'.2.2.1 hB); omega
      · have := (hpair_diff A').2 (Set.disjoint_right.mp hsep'.2.1 hC)
        have := (hpair_diff B').2 (Set.disjoint_right.mp hsep'.2.2.1 hC)
        have := (hpair_diff C').1 hC; omega
    have rebalance : ∀ (X Y : Set (Fin n)), Disjoint X Y →
        (∀ ⦃u : Fin n⦄, u ∈ X → ∀ ⦃v : Fin n⦄, v ∈ Y → ¬ G.Adj u v) →
        Y.ncard ≤ X.ncard → (X ∪ Y)ᶜ.ncard + (X.ncard - Y.ncard - 1) ≤ k →
        ∃ A'' B'' C'' : Set (Fin n), G.IsBalancedVertexSeparator A'' B'' C'' ∧ C''.ncard ≤ k := by
      intro X Y hXY hE hYX hZle
      by_cases hbal : X.ncard ≤ Y.ncard + 1
      · exact ⟨X, Y, (X ∪ Y)ᶜ, SimpleGraph.isBalancedVertexSeparator_iff.mpr
          ⟨hXY, disjoint_compl_right.mono_left Set.subset_union_left,
            disjoint_compl_right.mono_left Set.subset_union_right,
            Set.union_compl_self _, hbal, by omega, hE⟩, by omega⟩
      · obtain ⟨S, hSX, hScard⟩ :=
          subset_card_eq_of_le (by omega : X.ncard - Y.ncard - 1 ≤ X.ncard)
        have hXdiff : (X \ S).ncard = X.ncard - S.ncard := Set.ncard_sdiff hSX
        have hXS_disj : Disjoint (X ∪ Y)ᶜ S :=
          disjoint_compl_left.mono_right (hSX.trans Set.subset_union_left)
        refine ⟨X \ S, Y, (X ∪ Y)ᶜ ∪ S, SimpleGraph.isBalancedVertexSeparator_iff.mpr
          ⟨hXY.mono_left Set.sdiff_subset,
            Set.disjoint_union_right.mpr
              ⟨disjoint_compl_right.mono_left (Set.sdiff_subset.trans Set.subset_union_left),
                disjoint_sdiff_self_left⟩,
            Set.disjoint_union_right.mpr
              ⟨disjoint_compl_right.mono_left Set.subset_union_right, hXY.symm.mono_right hSX⟩,
            ?_, by omega, by omega, fun u hu v hv ↦ hE hu.1 hv⟩, ?_⟩
        · ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_univ,
            iff_true]; tauto
        · rw [Set.ncard_union_eq hXS_disj, hScard]; exact hZle
    rcases le_total B.ncard A.ncard with hBA | hAB_le
    · exact rebalance A B hAB hnoedge hBA hC_bound.1
    · exact rebalance B A hAB.symm (fun _ hv _ hu hadj ↦ hnoedge hu hv hadj.symm)
        hAB_le (by rw [Set.union_comm B A]; exact hC_bound.2)
  · rintro ⟨A, B, C, hsep, hC⟩
    have mk_side : ∀ (X Y Z : Set (Fin n)), G.IsBalancedVertexSeparator X Y Z →
        Z.ncard ≤ k → X.ncard = Y.ncard + 1 →
        ∃ A' B' C' : Set (Fin (n * 2 + 1)),
          IsExactVertexBisection H A' B' C' ∧ C'.ncard ≤ 2 * k + 1 := by
      intro X Y Z hXYZ hZk hXY_eq
      obtain ⟨hX1, hX2, hX3, hX4, _, _, hX7⟩ := SimpleGraph.isBalancedVertexSeparator_iff.mp hXYZ
      obtain ⟨v₀, hv₀⟩ : X.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [h, Set.ncard_empty] at hXY_eq; omega
      let x₀ := pairMap (v₀, false)
      have hx₀_mem : x₀ ∈ lift X := ⟨(v₀, false), ⟨hv₀, trivial⟩, rfl⟩
      have hx₀_notZ : x₀ ∉ lift Z := fun h ↦ Set.disjoint_left.mp (hlift_disj hX2) hx₀_mem h
      refine ⟨lift X \ {x₀}, insert iso (lift Y), insert x₀ (lift Z),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact Set.disjoint_insert_right.mpr
          ⟨fun h ↦ hlift_no_iso X h.1, (hlift_disj hX1).mono_left Set.sdiff_subset⟩
      · exact Set.disjoint_insert_right.mpr
          ⟨fun h ↦ h.2 rfl, (hlift_disj hX2).mono_left Set.sdiff_subset⟩
      · refine Set.disjoint_insert_left.mpr ⟨?_, Set.disjoint_insert_right.mpr
          ⟨fun h ↦ Set.disjoint_left.mp (hlift_disj hX1) hx₀_mem h, hlift_disj hX3⟩⟩
        rintro (h | h) <;> [exact hpm_iso (v₀, false) h.symm; exact hlift_no_iso Z h]
      · ext x; by_cases hxiso : x = iso
        · subst hxiso; simp
        · obtain ⟨q, -, rfl⟩ : x ∈ lift Set.univ := hlift_univ ▸ hxiso
          by_cases hqx : pairMap q = x₀
          · simp [hqx]
          · simp only [Set.mem_union, Set.mem_univ, iff_true]
            rcases Set.eq_univ_iff_forall.mp hX4 q.1 with (h | h) | h
            · left; left; exact ⟨⟨q, ⟨h, trivial⟩, rfl⟩, hqx⟩
            · left; right; right; exact ⟨q, ⟨h, trivial⟩, rfl⟩
            · right; right; exact ⟨q, ⟨h, trivial⟩, rfl⟩
      · rw [Set.ncard_sdiff_singleton_of_mem hx₀_mem, hlift_card X,
          Set.ncard_insert_of_notMem (hlift_no_iso Y), hlift_card Y, hXY_eq]; omega
      · rintro x hx y (rfl | hy) hadj
        · exact hno_iso_adj x hadj.symm
        · exact hlift_noedge hX1 hX7 hx.1 hy hadj
      · rw [Set.ncard_insert_of_notMem hx₀_notZ, hlift_card Z]; omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := SimpleGraph.isBalancedVertexSeparator_iff.mp hsep
    rcases Nat.lt_trichotomy A.ncard B.ncard with hlt | hEq | hgt
    · exact mk_side B A C hsep.symm hC (by omega)
    · refine ⟨lift A, lift B, insert iso (lift C), ⟨hlift_disj h1,
        Set.disjoint_insert_right.mpr ⟨hlift_no_iso A, hlift_disj h2⟩,
        Set.disjoint_insert_right.mpr ⟨hlift_no_iso B, hlift_disj h3⟩, ?_,
        by rw [hlift_card A, hlift_card B, hEq], hlift_noedge h1 h7⟩, ?_⟩
      · ext x; by_cases hxiso : x = iso
        · subst hxiso; simp
        · obtain ⟨q, -, rfl⟩ : x ∈ lift Set.univ := hlift_univ ▸ hxiso
          simp only [Set.mem_union, Set.mem_univ, iff_true]
          rcases Set.eq_univ_iff_forall.mp h4 q.1 with (h | h) | h
          · left; left; exact ⟨q, ⟨h, trivial⟩, rfl⟩
          · left; right; exact ⟨q, ⟨h, trivial⟩, rfl⟩
          · right; right; exact ⟨q, ⟨h, trivial⟩, rfl⟩
      · rw [Set.ncard_insert_of_notMem (hlift_no_iso C), hlift_card C]; omega
    · exact mk_side A B C hsep hC (by omega)

/-- `vbToExactVertexBisection` is computable in polynomial time under `encodeVertexBisection`. -/
theorem computableInPolyTime_vbToExactVertexBisection :
    ComputableInPolyTime encodeVertexBisection encodeVertexBisection
      vbToExactVertexBisection := by
  let enc2 := encodeProdList (encodeProdList encodeVertexBisection unaryUnit) unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hNI := padd (pmul computableInPolyTime_numVertices_vertexBisection (pconst 2)) (pconst 1)
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (VertexBisectionInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    (pfst.comp pfst).comp (computableInPolyTime_graph_vertexBisection.comp hbits0)
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (VertexBisectionInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_numVertices_vertexBisection
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (VertexBisectionInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hadjG := pgetD hbits2 (padd (pmul (pdiv hu2 (pconst 2)) hn2) (pdiv psnd (pconst 2)))
  have hedge := (plt hu2 (pmul hn2 (pconst 2))).and ((plt psnd (pmul hn2 (pconst 2))).and
    ((peq hu2 psnd).not.and ((peq (pdiv hu2 (pconst 2)) (pdiv psnd (pconst 2))).or hadjG)))
  have hGOut : ComputableInPolyTime encodeVertexBisection SimpleGraph.encodeFinGraph
      (fun I ↦ (vbToExactVertexBisection I).1) := by
    refine polyTime_finGraph hNI hedge fun I ↦ ?_
    rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range _ _ _ fun u ↦ map_finRange_eq_range _ _ _ fun v ↦ ?_
    classical
    dsimp only [vbToExactVertexBisection] at u v ⊢
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, ne_eq, Fin.ext_iff, addIsolatedVertexFin, cliqueBlowup_adj_iff]
    constructor <;> rintro ⟨hu, hv, hne, hdiv | hadj⟩
    · exact ⟨hu, hv, hne, Or.inl hdiv⟩
    · refine ⟨hu, hv, hne, Or.inr ?_⟩
      have hbit := encodeFinGraph_getD_entry I.1 ⟨u.1 / 2, by omega⟩ ⟨v.1 / 2, by omega⟩
      change (SimpleGraph.encodeFinGraph I.1).getD
        ((u.1 / 2) * I.1.1 + v.1 / 2) false = _ at hbit
      rw [hbit, decide_eq_true_iff]; exact hadj
    · exact ⟨hu, hv, hne, Or.inl hdiv⟩
    · refine ⟨hu, hv, hne, Or.inr ?_⟩
      have hbit := encodeFinGraph_getD_entry I.1 ⟨u.1 / 2, by omega⟩ ⟨v.1 / 2, by omega⟩
      change (SimpleGraph.encodeFinGraph I.1).getD
        ((u.1 / 2) * I.1.1 + v.1 / 2) false = _ at hbit
      rw [hbit, decide_eq_true_iff] at hadj; exact hadj
  exact polyTime_reencode_out
    (hGOut.prodMk (padd (pmul (pconst 2) computableInPolyTime_target_vertexBisection) (pconst 1)))
    fun I ↦ by rw [encodeVertexBisection_def]; rfl

theorem polyTimeManyOneReducible_vb_exactVertexBisection :
    PolyTimeManyOneReducible encodeVertexBisection encodeVertexBisection
      vertexBisectionLanguage exactVertexBisectionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨vbToExactVertexBisection, computableInPolyTime_vbToExactVertexBisection,
      fun I ↦ (vbToExactVertexBisection_mem_iff I).symm⟩

theorem polyTimeManyOneReducible_threeSAT_evb :
    PolyTimeManyOneReducible encodeThreeSAT encodeVertexBisection
      threeSATLanguage exactVertexBisectionLanguage :=
  (polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_vertexBisection).trans
    polyTimeManyOneReducible_vb_exactVertexBisection

theorem exactVertexBisectionLanguage_isNPHard :
    IsNPHard encodeVertexBisection exactVertexBisectionLanguage :=
  IsNPHard.of_manyOneReducible vertexBisectionLanguage_isNPHard
    polyTimeManyOneReducible_vb_exactVertexBisection

end ExactVertexBisection

end Papers.arxiv_2502_15982

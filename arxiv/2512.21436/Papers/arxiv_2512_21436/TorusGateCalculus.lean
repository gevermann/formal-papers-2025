module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.PauliWord

/-!
# Multi-Qubit Clifford Gate-Set Conjugation Calculus

This module develops finite-support product Clifford unitaries on `QuantumInformation.QubitSpace n`
used throughout the torus duality circuit: unitary conjugation helpers (`conjStarAlgAut_mul_apply`,
`conjStarAlgAut_star_conj`), symmetric-difference folds (`symmDiffFold`), commuting controlled-$Z$
products (`czProd`), sitewise Hadamard products (`hadamardProd`), disjoint controlled-$X$ products
(`cxDisjointProd`), and controlled-$X$ staircases (`cxStaircase`), together with their exact
`Unitary.conjStarAlgAut` action on Pauli words.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section PauliWordGateSetCalculus

variable {n : ℕ}

lemma conjStarAlgAut_mul_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u v : unitary A) (x : A) :
    Unitary.conjStarAlgAut ℂ A (u * v) x =
      Unitary.conjStarAlgAut ℂ A u (Unitary.conjStarAlgAut ℂ A v x) := by
  rw [map_mul]; rfl

lemma conjStarAlgAut_star_conj {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : unitary A) (x : A) :
    Unitary.conjStarAlgAut ℂ A (star u) (Unitary.conjStarAlgAut ℂ A u x) = x := by
  rw [← conjStarAlgAut_mul_apply, Unitary.star_mul_self, map_one]; rfl

lemma hadamardUnitary_mul_comm (i j : Fin n) :
    Commute (hadamardUnitary i) (hadamardUnitary j) := by
  ext1; simpa [Module.End.mul_eq_comp] using hadamardOp_comp_hadamardOp_comm i j

lemma czUnitary_mul_comm (a b c d : Fin n) : Commute (czUnitary a b) (czUnitary c d) := by
  ext1; simpa [Module.End.mul_eq_comp] using czOp_comp_czOp_comm a b c d

lemma czUnitary_mul_self (a b : Fin n) : czUnitary a b * czUnitary a b = 1 := by
  ext1
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, coe_czUnitary, Module.End.mul_eq_comp]
  exact czOp_comp_self' a b

lemma cxUnitary_mul_comm {c t c' t' : Fin n} (htc : t ≠ c') (hct' : c ≠ t') :
    Commute (cxUnitary c t) (cxUnitary c' t') := by
  ext1; simpa [Module.End.mul_eq_comp] using cxOp_comp_cxOp_comm htc hct'

private lemma symmDiff_empty_right' {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff s ∅ = s := by
  rw [← Finset.bot_eq_empty, symmDiff_bot]

private lemma symmDiff_empty_left' {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff ∅ s = s := by
  rw [← Finset.bot_eq_empty, bot_symmDiff]

/-- Symmetric-difference fold over a finset. -/
def symmDiffFold {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) : Finset β :=
  have : Std.Commutative (symmDiff : Finset β → Finset β → Finset β) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset β → Finset β → Finset β) := ⟨symmDiff_assoc⟩
  s.fold symmDiff ∅ f

@[simp] lemma symmDiffFold_empty {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    symmDiffFold (∅ : Finset α) f = ∅ := by
  classical exact Finset.fold_empty

lemma symmDiffFold_insert {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α}
    {a : α} (ha : a ∉ s) (f : α → Finset β) :
    symmDiffFold (insert a s) f = symmDiff (f a) (symmDiffFold s f) := by
  classical exact Finset.fold_insert ha

lemma mem_symmDiffFold_iff {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (b : β) : b ∈ symmDiffFold s f ↔ Odd (s.filter (fun a ↦ b ∈ f a)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [symmDiffFold_insert ha, Finset.mem_symmDiff, ih, Finset.filter_insert]
      by_cases hb : b ∈ f a
      · simp [hb, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1),
          Nat.odd_add_one]
      · simp [hb]

lemma symmDiffFold_singleton {α β : Type*} [DecidableEq β] (a : α) (f : α → Finset β) :
    symmDiffFold ({a} : Finset α) f = f a := by
  classical rw [symmDiffFold, Finset.fold_singleton, symmDiff_empty_right']

lemma symmDiffFold_eq_empty {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (hf : ∀ a ∈ s, f a = ∅) : symmDiffFold s f = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [symmDiffFold_insert ha, hf a (Finset.mem_insert_self a s), symmDiff_empty_left',
        ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

lemma symmDiffFold_eq_biUnion {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → Finset β) (T : Finset β)
    (huniq : ∀ b, ∀ a₁ ∈ s, ∀ a₂ ∈ s, b ∈ g a₁ → b ∈ g a₂ → a₁ = a₂)
    (hmem : ∀ b, b ∈ T ↔ ∃ a ∈ s, b ∈ g a) : symmDiffFold s g = T := by
  classical
  ext b; rw [mem_symmDiffFold_iff, hmem]
  have hle : (s.filter (fun a ↦ b ∈ g a)).card ≤ 1 := Finset.card_le_one.mpr fun a₁ h₁ a₂ h₂ ↦
    huniq b a₁ (Finset.mem_filter.mp h₁).1 a₂ (Finset.mem_filter.mp h₂).1
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  refine ⟨fun ho ↦ ?_, fun ⟨a, ha, hb⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (Nat.pos_of_ne_zero fun h0 ↦ absurd (by rw [h0] at ho; exact ho) (by decide))
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  · simp [le_antisymm hle (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩⟩)]

lemma pauliXProd_noncommProd {α : Type*} (s : Finset α) (f : α → Finset (Fin n)) :
    s.noncommProd (fun a ↦ pauliXProd (f a)) (fun _ _ _ _ _ ↦ pauliXProd_comm _ _) =
      pauliXProd (symmDiffFold s f) := by
  classical
  suffices h : ∀ (t : Finset α)
      (ht : (↑t : Set α).Pairwise (Function.onFun Commute fun a ↦ pauliXProd (f a))),
      t.noncommProd (fun a ↦ pauliXProd (f a)) ht = pauliXProd (symmDiffFold t f) from h s _
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro ht
      rw [Finset.noncommProd_empty, symmDiffFold_empty, pauliXProd_empty]
  | insert a t ha ih =>
      intro ht
      rw [Finset.noncommProd_insert_of_notMem t a _ ht ha,
        ih (ht.mono (Finset.subset_insert a t)), pauliXProd_mul, symmDiffFold_insert ha]

lemma pauliZProd_noncommProd {α : Type*} (s : Finset α) (f : α → Finset (Fin n)) :
    s.noncommProd (fun a ↦ pauliZProd (f a)) (fun _ _ _ _ _ ↦ pauliZProd_comm _ _) =
      pauliZProd (symmDiffFold s f) := by
  classical
  suffices h : ∀ (t : Finset α)
      (ht : (↑t : Set α).Pairwise (Function.onFun Commute fun a ↦ pauliZProd (f a))),
      t.noncommProd (fun a ↦ pauliZProd (f a)) ht = pauliZProd (symmDiffFold t f) from h s _
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro ht
      rw [Finset.noncommProd_empty, symmDiffFold_empty, pauliZProd_empty]
  | insert a t ha ih =>
      intro ht
      rw [Finset.noncommProd_insert_of_notMem t a _ ht ha,
        ih (ht.mono (Finset.subset_insert a t)), pauliZProd_mul, symmDiffFold_insert ha]

/-- Product of commuting controlled-$Z$ gates over an edge finset `edges`. -/
noncomputable def czProd (edges : Finset (Fin n × Fin n)) :
    unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  edges.noncommProd (fun e ↦ czUnitary e.1 e.2) (fun _ _ _ _ _ ↦ czUnitary_mul_comm _ _ _ _)

lemma czProd_empty : czProd (∅ : Finset (Fin n × Fin n)) = 1 := Finset.noncommProd_empty _ _

lemma czProd_insert {edges : Finset (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∉ edges) :
    czProd (insert e edges) = czUnitary e.1 e.2 * czProd edges :=
  Finset.noncommProd_insert_of_notMem edges e _ _ he

lemma czProd_mul_czProd (E₁ E₂ : Finset (Fin n × Fin n)) :
    czProd E₁ * czProd E₂ = czProd (symmDiff E₁ E₂) := by
  classical
  induction E₁ using Finset.induction_on with
  | empty => rw [czProd_empty, one_mul, symmDiff_empty_left']
  | insert e E₁ he ih =>
      rw [czProd_insert he, mul_assoc, ih]; by_cases he2 : e ∈ E₂
      · conv_lhs => rhs; rw [← Finset.insert_erase (Finset.mem_symmDiff.mpr (Or.inr ⟨he2, he⟩)),
          czProd_insert (Finset.notMem_erase e _)]
        rw [← mul_assoc, czUnitary_mul_self, one_mul]; congr 1
        ext x; by_cases hx : x = e <;> simp [Finset.mem_symmDiff, hx, he, he2]
      · rw [← czProd_insert (by simp [Finset.mem_symmDiff, he, he2])]; congr 1
        ext x; by_cases hx : x = e <;> simp [Finset.mem_symmDiff, hx, he, he2]

/-- Conjugation of `pauliXProd sx * pauliZProd sz` by `czProd edges` (`∀ e ∈ edges, e.1 ≠ e.2`).
-/
theorem conjStarAlgAut_czProd (edges : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ edges, e.1 ≠ e.2) (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czProd edges) (pauliXProd sx * pauliZProd sz) =
      ((-1 : ℂ) ^ (edges.filter (fun e ↦ e.1 ∈ sx ∧ e.2 ∈ sx)).card) •
        (pauliXProd sx * pauliZProd (symmDiff sz (symmDiffFold edges
          (fun e ↦ symmDiff (if e.1 ∈ sx then {e.2} else ∅)
            (if e.2 ∈ sx then {e.1} else ∅))))) := by
  classical
  induction edges using Finset.induction_on with
  | empty => simp [czProd_empty, symmDiff_empty_right']
  | insert e edges he ih =>
      rw [czProd_insert he, conjStarAlgAut_mul_apply,
        ih (fun x hx ↦ hne x (Finset.mem_insert_of_mem hx)), map_smul,
        conjStarAlgAut_czUnitary_pauliWord (hne e (Finset.mem_insert_self e edges)), smul_smul,
        symmDiffFold_insert he, Finset.filter_insert, symmDiff_assoc, symmDiff_assoc,
        symmDiff_comm (symmDiffFold _ _), ← symmDiff_assoc]; congr 1
      by_cases hep : e.1 ∈ sx ∧ e.2 ∈ sx
      · simp [hep, Finset.card_insert_of_notMem (fun h ↦ he (Finset.mem_filter.mp h).1),
          pow_succ', mul_comm]
      · simp [hep]

/-- Product of commuting sitewise Hadamard gates over `S : Finset (Fin n)`. -/
noncomputable def hadamardProd (S : Finset (Fin n)) :
    unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  S.noncommProd hadamardUnitary (fun _ _ _ _ _ ↦ hadamardUnitary_mul_comm _ _)

lemma hadamardProd_empty : hadamardProd (∅ : Finset (Fin n)) = 1 := Finset.noncommProd_empty _ _

lemma hadamardProd_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    hadamardProd (insert i S) = hadamardUnitary i * hadamardProd S :=
  Finset.noncommProd_insert_of_notMem S i _ _ hi

/-- Conjugation of `pauliXProd sx * pauliZProd sz` by `hadamardProd S`. -/
theorem conjStarAlgAut_hadamardProd (S sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardProd S) (pauliXProd sx * pauliZProd sz) =
      ((-1 : ℂ) ^ (S ∩ sx ∩ sz).card) •
        (pauliXProd (symmDiff sx (S ∩ symmDiff sx sz)) *
          pauliZProd (symmDiff sz (S ∩ symmDiff sx sz))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hadamardProd_empty, symmDiff_empty_right']
  | insert i S hi ih =>
      rw [hadamardProd_insert hi, conjStarAlgAut_mul_apply, ih, map_smul,
        conjStarAlgAut_hadamardUnitary_pauliWord, smul_smul]
      have hset : ∀ A : Finset (Fin n),
          (if (i ∈ symmDiff sx (S ∩ symmDiff sx sz)) ≠
              (i ∈ symmDiff sz (S ∩ symmDiff sx sz)) then
            symmDiff (symmDiff A (S ∩ symmDiff sx sz)) {i}
            else symmDiff A (S ∩ symmDiff sx sz)) =
            symmDiff A (insert i S ∩ symmDiff sx sz) := fun A ↦ by
        simp only [Finset.mem_symmDiff, hi, Finset.mem_inter, false_and, not_false_eq_true,
          and_true, or_false]
        ext j; by_cases hj : j = i
        · subst hj; by_cases hx : j ∈ sx <;> by_cases hz : j ∈ sz <;> by_cases hA : j ∈ A <;>
            simp [Finset.mem_symmDiff, hi, hx, hz, hA]
        · split_ifs <;> simp [Finset.mem_symmDiff, hj]
      rw [hset sx, hset sz]; congr 1
      by_cases hxp : i ∈ sx ∧ i ∈ sz
      · rw [show insert i S ∩ sx ∩ sz = insert i (S ∩ (sx ∩ sz)) by
            ext j; by_cases hj : j = i <;> simp [hj, hxp],
          Finset.card_insert_of_notMem (fun h ↦ hi (Finset.mem_inter.mp h).1), pow_succ']
        simp [Finset.mem_symmDiff, hi, hxp, Finset.inter_assoc, mul_comm]
      · simp [Finset.mem_symmDiff, hi, hxp, show insert i S ∩ sx ∩ sz = S ∩ sx ∩ sz by
          ext j; by_cases hj : j = i <;> simp [hj, hxp]]

/-- Product of pairwise-commuting controlled-$X$ gates over `edges` (`e₁.2 ≠ e₂.1`). -/
noncomputable def cxDisjointProd (edges : Finset (Fin n × Fin n))
    (htc : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 ≠ e₂.1) :
    unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  edges.noncommProd (fun e ↦ cxUnitary e.1 e.2)
    (fun _ h₁ _ h₂ _ ↦ cxUnitary_mul_comm (htc _ h₁ _ h₂) (htc _ h₂ _ h₁).symm)

/-- Conjugation of `pauliXProd sx * pauliZProd sz` by `cxDisjointProd edges htc`. -/
theorem conjStarAlgAut_cxDisjoint (edges : Finset (Fin n × Fin n))
    (htc : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 ≠ e₂.1) (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxDisjointProd edges htc) (pauliXProd sx * pauliZProd sz) =
      pauliXProd (symmDiff sx (symmDiffFold edges (fun e ↦ if e.1 ∈ sx then {e.2} else ∅))) *
        pauliZProd (symmDiff sz
          (symmDiffFold edges (fun e ↦ if e.2 ∈ sz then {e.1} else ∅))) := by
  classical
  induction edges using Finset.induction_on with
  | empty =>
      rw [show cxDisjointProd (∅ : Finset (Fin n × Fin n)) htc = 1 from
        Finset.noncommProd_empty _ _, map_one]; simp [symmDiff_empty_right']
  | insert e edges he ih =>
      have htc_s : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 ≠ e₂.1 :=
        fun e₁ h₁ e₂ h₂ ↦ htc e₁ (Finset.mem_insert_of_mem h₁) e₂ (Finset.mem_insert_of_mem h₂)
      have hne_e : e.1 ≠ e.2 :=
        (htc e (Finset.mem_insert_self e edges) e (Finset.mem_insert_self e edges)).symm
      rw [show cxDisjointProd (insert e edges) htc =
          cxUnitary e.1 e.2 * cxDisjointProd edges htc_s from
        Finset.noncommProd_insert_of_notMem edges e _ _ he, conjStarAlgAut_mul_apply, ih htc_s,
        conjStarAlgAut_cxUnitary_pauliWord hne_e]
      have hnx : edges.filter (fun x ↦
          e.1 ∈ (if x.1 ∈ sx then ({x.2} : Finset (Fin n)) else ∅)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx h ↦ by
          split_ifs at h <;> [exact htc x (Finset.mem_insert_of_mem hx) e
            (Finset.mem_insert_self e edges) (Finset.mem_singleton.mp h).symm; simp at h]
      have hnz : edges.filter (fun x ↦
          e.2 ∈ (if x.2 ∈ sz then ({x.1} : Finset (Fin n)) else ∅)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx h ↦ by
          split_ifs at h <;> [exact htc e (Finset.mem_insert_self e edges) x
            (Finset.mem_insert_of_mem hx) (Finset.mem_singleton.mp h); simp at h]
      simp only [Finset.mem_symmDiff, mem_symmDiffFold_iff, hnx, hnz, Finset.card_empty,
        Nat.not_odd_zero, not_false_eq_true, and_true, false_and, or_false,
        symmDiffFold_insert he]
      refine congrArg₂ (· * ·) (congrArg pauliXProd ?_) (congrArg pauliZProd ?_) <;>
        rw [symmDiff_assoc, symmDiff_comm (symmDiffFold _ _)]

/-- Controlled-$X$ staircase `CX_{f(b), f(b-1)} * ... * CX_{f(a), f(a-1)}` (`a` innermost). -/
noncomputable def cxStaircase (a b : ℕ) (f : ℕ → Fin n) :
    unitary (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
  (List.range' a (b + 1 - a)).foldr (fun k acc ↦ acc * cxUnitary (f k) (f (k - 1))) 1

lemma cxStaircase_of_lt {a b : ℕ} (hab : b < a) (f : ℕ → Fin n) : cxStaircase a b f = 1 := by
  simp [cxStaircase, show b + 1 - a = 0 by omega]

lemma foldr_mul_unitary {M : Type*} [Monoid M] (g : ℕ → M) (z : M) (l : List ℕ) :
    l.foldr (fun k acc ↦ acc * g k) z = z * l.foldr (fun k acc ↦ acc * g k) 1 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih, mul_assoc]

lemma cxStaircase_succ {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → Fin n) :
    cxStaircase a (b + 1) f = cxUnitary (f (b + 1)) (f b) * cxStaircase a b f := by
  have hrange : List.range' a (b + 1 + 1 - a) = List.range' a (b + 1 - a) ++ [b + 1] := by
    rw [show b + 1 + 1 - a = (b + 1 - a) + 1 by omega, List.range'_concat]
    simp only [Nat.one_mul, show a + (b + 1 - a) = b + 1 by omega]
  rw [cxStaircase, hrange, List.foldr_concat, one_mul,
    foldr_mul_unitary (fun k ↦ cxUnitary (f k) (f (k - 1)))]; simp only [Nat.add_sub_cancel]; rfl

/-- Transformed Pauli-$X$ support after `cxStaircase a b f`. -/
def cxStaircaseXSet (a b : ℕ) (f : ℕ → Fin n) (sx : Finset (Fin n)) : Finset (Fin n) :=
  symmDiff sx (((Finset.Icc a b).filter (fun j ↦ f j ∈ sx)).image (fun j ↦ f (j - 1)))

/-- Transformed Pauli-$Z$ support after `cxStaircase a b f`. -/
def cxStaircaseZSet (a b : ℕ) (f : ℕ → Fin n) (sz : Finset (Fin n)) : Finset (Fin n) :=
  (sz \ (Finset.Icc a b).image f) ∪
    ((Finset.Icc a b).filter
      (fun k ↦ Odd ((Finset.Icc (a - 1) k).filter (fun j ↦ f j ∈ sz)).card)).image f

private lemma mem_cxStaircaseXSet_of_notMem {a b : ℕ} (f : ℕ → Fin n) (sx : Finset (Fin n))
    {q : Fin n} (hq : ∀ j ∈ Set.Icc a b, f (j - 1) ≠ q) :
    q ∈ cxStaircaseXSet a b f sx ↔ q ∈ sx := by
  rw [cxStaircaseXSet, Finset.mem_symmDiff]
  have hn : q ∉ ((Finset.Icc a b).filter (fun j ↦ f j ∈ sx)).image (fun j ↦ f (j - 1)) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    rintro ⟨j, hj, h⟩; exact hq j hj.1 h
  simp [hn]

lemma mem_cxStaircaseZSet_of_mem {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) (sz : Finset (Fin n))
    {k : ℕ} (hk1 : a ≤ k) (hk2 : k ≤ b) :
    f k ∈ cxStaircaseZSet a b f sz ↔
      Odd ((Finset.Icc (a - 1) k).filter (fun j ↦ f j ∈ sz)).card := by
  rw [cxStaircaseZSet, Finset.mem_union, Finset.mem_sdiff]
  have hm : f k ∈ (Finset.Icc a b).image f :=
    Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  simp only [hm, not_true_eq_false, and_false, false_or, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc]
  exact ⟨fun ⟨j, ⟨⟨_, hj2⟩, ho⟩, he⟩ ↦ hinj ⟨by omega, hj2⟩ ⟨by omega, hk2⟩ he ▸ ho,
    fun ho ↦ ⟨k, ⟨⟨hk1, hk2⟩, ho⟩, rfl⟩⟩

lemma mem_cxStaircaseZSet_of_notMem {a b : ℕ} (f : ℕ → Fin n) (sz : Finset (Fin n)) {q : Fin n}
    (hq : ∀ k ∈ Set.Icc a b, f k ≠ q) : q ∈ cxStaircaseZSet a b f sz ↔ q ∈ sz := by
  simp only [cxStaircaseZSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_filter]
  refine ⟨?_, fun h ↦ Or.inl ⟨h, fun ⟨k, hk, he⟩ ↦ hq k hk he⟩⟩
  rintro (⟨h, _⟩ | ⟨k, hk, he⟩); exacts [h, absurd he (hq k hk.1)]

private lemma mem_cxStaircaseZSet_end {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b)
    (f : ℕ → Fin n) (hinj : Set.InjOn f (Set.Icc (a - 1) b)) (sz : Finset (Fin n)) :
    f b ∈ cxStaircaseZSet a b f sz ↔
      Odd ((Finset.Icc (a - 1) b).filter (fun j ↦ f j ∈ sz)).card := by
  by_cases hba : b = a - 1
  · subst hba; rw [mem_cxStaircaseZSet_of_notMem f sz (fun k hk ↦ by
      rcases hk with ⟨h1, h2⟩; omega), Finset.Icc_self, Finset.filter_singleton]
    split_ifs with h <;> simp [h, Nat.odd_iff]
  · exact mem_cxStaircaseZSet_of_mem ha f hinj sz (by omega) le_rfl

private lemma conjStarAlgAut_cxStaircase_add {a : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (d : ℕ) (hinj : Set.InjOn f (Set.Icc (a - 1) (a - 1 + d))) (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxStaircase a (a - 1 + d) f) (pauliXProd sx * pauliZProd sz) =
      pauliXProd (cxStaircaseXSet a (a - 1 + d) f sx) *
        pauliZProd (cxStaircaseZSet a (a - 1 + d) f sz) := by
  induction d with
  | zero =>
      rw [Nat.add_zero, cxStaircase_of_lt (by omega : a - 1 < a), map_one]
      simp [cxStaircaseXSet, cxStaircaseZSet, Finset.Icc_eq_empty (by omega : ¬ a ≤ a - 1),
        symmDiff_empty_right']
  | succ d ih =>
      have hinj_p := hinj.mono (Set.Icc_subset_Icc_right (by omega : a - 1 + d ≤ a - 1 + (d + 1)))
      have hstep := cxStaircase_succ (a := a) (b := a - 1 + d) (by omega) f
      rw [show a - 1 + (d + 1) = a - 1 + d + 1 by omega] at hinj ⊢
      have hne : f (a - 1 + d + 1) ≠ f (a - 1 + d) := fun h ↦ by
        have := hinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
      rw [hstep, conjStarAlgAut_mul_apply, ih hinj_p, conjStarAlgAut_cxUnitary_pauliWord hne]
      have hx_top : f (a - 1 + d + 1) ∈ cxStaircaseXSet a (a - 1 + d) f sx ↔
          f (a - 1 + d + 1) ∈ sx := mem_cxStaircaseXSet_of_notMem f sx fun j hj h ↦ by
        have hj1 := hj.1; have hj2 := hj.2
        have := hinj ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ h; omega
      have hz_top : f (a - 1 + d + 1) ∈ cxStaircaseZSet a (a - 1 + d) f sz ↔
          f (a - 1 + d + 1) ∈ sz := mem_cxStaircaseZSet_of_notMem f sz fun k hk h ↦ by
        have hk1 := hk.1; have hk2 := hk.2
        have := hinj ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ h; omega
      refine congrArg₂ (· * ·) (congrArg pauliXProd ?_) (congrArg pauliZProd ?_)
      · have hsplit : Finset.Icc a (a - 1 + d + 1) =
            insert (a - 1 + d + 1) (Finset.Icc a (a - 1 + d)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : f (a - 1 + d) ∉ ((Finset.Icc a (a - 1 + d)).filter
            (fun j ↦ f j ∈ sx)).image (fun j ↦ f (j - 1)) := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨j, hj, hfeq⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          have hj1 := hj.1.1; have hj2 := hj.1.2
          have := hinj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hfeq; omega
        conv_rhs => rw [cxStaircaseXSet, hsplit, Finset.filter_insert]
        by_cases hf : f (a - 1 + d + 1) ∈ sx
        · simp only [hx_top.mpr hf, hf, ↓reduceIte, Finset.image_insert, Nat.add_sub_cancel]
          rw [cxStaircaseXSet, symmDiff_assoc]; congr 1
          ext q; by_cases hq : q = f (a - 1 + d) <;> simp [Finset.mem_symmDiff, hq, hnot]
        · simp only [mt hx_top.mp hf, hf, ↓reduceIte, symmDiff_empty_right']; rw [cxStaircaseXSet]
      · ext q; rw [Finset.mem_symmDiff]; by_cases hq : q = f (a - 1 + d + 1)
        · subst hq; rw [hz_top, mem_cxStaircaseZSet_of_mem ha f hinj sz (by omega) (by omega),
            show Finset.Icc (a - 1) (a - 1 + d + 1) =
              insert (a - 1 + d + 1) (Finset.Icc (a - 1) (a - 1 + d)) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.filter_insert]
          simp only [mem_cxStaircaseZSet_end ha (by omega) f hinj_p sz]
          have hn : a - 1 + d + 1 ∉
              (Finset.Icc (a - 1) (a - 1 + d)).filter (fun j ↦ f j ∈ sz) := by simp
          by_cases hf : f (a - 1 + d + 1) ∈ sz <;> by_cases ho :
              Odd ((Finset.Icc (a - 1) (a - 1 + d)).filter (fun j ↦ f j ∈ sz)).card <;>
            simp [hf, ho, Finset.card_insert_of_notMem hn, Nat.odd_add_one]
        · have hnot : q ∉ (if f (a - 1 + d) ∈ cxStaircaseZSet a (a - 1 + d) f sz then
              ({f (a - 1 + d + 1)} : Finset (Fin n)) else ∅) := by split_ifs <;> simp [hq]
          simp only [hnot, not_false_eq_true, and_true, false_and, or_false]
          by_cases hmem : ∃ k ∈ Set.Icc a (a - 1 + d), f k = q
          · rcases hmem with ⟨k, hk, rfl⟩
            have hk1 := hk.1; have hk2 := hk.2
            rw [mem_cxStaircaseZSet_of_mem ha f hinj_p sz hk1 hk2,
              mem_cxStaircaseZSet_of_mem ha f hinj sz hk1 (by omega)]
          · push Not at hmem
            rw [mem_cxStaircaseZSet_of_notMem f sz hmem, mem_cxStaircaseZSet_of_notMem f sz
              fun k hk h ↦ by
                have hk1 := hk.1; have hk2 := hk.2
                by_cases hk' : k = a - 1 + d + 1
                · subst hk'; exact hq h.symm
                · exact hmem k ⟨hk1, by omega⟩ h]

/-- Exact Pauli-word conjugation under `cxStaircase a b f` (`1 ≤ a`, `f` injective on `[a-1, b]`).
-/
theorem conjStarAlgAut_cxStaircase {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxStaircase a b f) (pauliXProd sx * pauliZProd sz) =
      pauliXProd (cxStaircaseXSet a b f sx) * pauliZProd (cxStaircaseZSet a b f sz) := by
  by_cases hba : b < a
  · rw [cxStaircase_of_lt hba, map_one]; simp only [cxStaircaseXSet, cxStaircaseZSet,
      Finset.Icc_eq_empty (by omega : ¬ a ≤ b), Finset.filter_empty, Finset.image_empty,
      Finset.sdiff_empty, Finset.union_empty, symmDiff_empty_right']; rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a - 1 ≤ b)
    exact conjStarAlgAut_cxStaircase_add ha f d hinj sx sz

lemma cxStaircaseXSet_of_disjoint {a b : ℕ} (f : ℕ → Fin n) {sx : Finset (Fin n)}
    (hd : ∀ j ∈ Set.Icc a b, f j ∉ sx) : cxStaircaseXSet a b f sx = sx := by
  simp [cxStaircaseXSet, Finset.filter_eq_empty_iff.mpr fun j hj h ↦
    hd j (Finset.mem_Icc.mp hj) h]

lemma cxStaircaseXSet_singleton {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {k : ℕ} (hk1 : a ≤ k) (hk2 : k ≤ b) :
    cxStaircaseXSet a b f {f k} = {f k, f (k - 1)} := by
  have hf : (Finset.Icc a b).filter (fun j ↦ f j ∈ ({f k} : Finset (Fin n))) = {k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨hj, h⟩ ↦ hinj ⟨by omega, hj.2⟩ ⟨by omega, hk2⟩ h,
      fun h ↦ ⟨h ▸ ⟨hk1, hk2⟩, h ▸ rfl⟩⟩
  have hne : f k ≠ f (k - 1) := fun h ↦ by
    have := hinj ⟨by omega, hk2⟩ ⟨by omega, by omega⟩ h; omega
  rw [cxStaircaseXSet, hf, Finset.image_singleton]; ext q
  by_cases h1 : q = f k <;> by_cases h2 : q = f (k - 1) <;>
    simp [Finset.mem_symmDiff, h1, h2, hne, hne.symm]

lemma cxStaircaseZSet_eq_of_Icc {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {sz : Finset (Fin n)} (T : Finset (Fin n))
    (S₀ : Finset ℕ) (hsz : ∀ j ∈ Set.Icc (a - 1) b, f j ∈ sz ↔ j ∈ S₀)
    (hnot : ∀ q, (∀ k ∈ Set.Icc a b, f k ≠ q) → (q ∈ T ↔ q ∈ sz))
    (hmem : ∀ k ∈ Set.Icc a b, f k ∈ T ↔ Odd (Finset.Icc (a - 1) k ∩ S₀).card) :
    cxStaircaseZSet a b f sz = T := by
  ext q; by_cases hm : ∃ k ∈ Set.Icc a b, f k = q
  · rcases hm with ⟨k, hk, rfl⟩
    have hk1 := hk.1; have hk2 := hk.2
    rw [mem_cxStaircaseZSet_of_mem ha f hinj sz hk1 hk2, hmem k hk]
    have hf : (Finset.Icc (a - 1) k).filter (fun j ↦ f j ∈ sz) = Finset.Icc (a - 1) k ∩ S₀ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
      exact and_congr_right fun hj ↦ hsz j ⟨hj.1, hj.2.trans hk2⟩
    rw [hf]
  · push Not at hm; rw [mem_cxStaircaseZSet_of_notMem f sz hm, hnot q hm]

lemma cxStaircaseZSet_of_disjoint {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {sz : Finset (Fin n)}
    (hd : ∀ j ∈ Set.Icc (a - 1) b, f j ∉ sz) : cxStaircaseZSet a b f sz = sz :=
  cxStaircaseZSet_eq_of_Icc ha f hinj sz ∅ (fun j hj ↦ by simp [hd j hj])
    (fun _ _ ↦ Iff.rfl) fun k hk ↦ by
      have hk1 := hk.1; have hk2 := hk.2
      simp [hd k ⟨by omega, hk2⟩]

lemma cxStaircaseZSet_singleton_top {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {sz : Finset (Fin n)}
    (hsz : ∀ j ∈ Set.Icc (a - 1) b, f j ∈ sz ↔ j = b) : cxStaircaseZSet a b f sz = sz :=
  cxStaircaseZSet_eq_of_Icc ha f hinj sz {b} (fun j hj ↦ by simpa using hsz j hj)
    (fun _ _ ↦ Iff.rfl) fun k hk ↦ by
      have hk1 := hk.1; have hk2 := hk.2
      have hinter : Finset.Icc (a - 1) k ∩ {b} = if k = b then {b} else ∅ := by
        ext j; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
        split_ifs with hkb
        · subst hkb; simp only [Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, h ▸ le_rfl⟩, h⟩⟩
        · simp only [Finset.notMem_empty, iff_false]; rintro ⟨⟨_, hjk⟩, rfl⟩; omega
      rw [hsz k ⟨by omega, hk2⟩, hinter]
      by_cases hkb : k = b <;> simp [hkb]

lemma cxStaircaseZSet_pair {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {sz : Finset (Fin n)} {r : ℕ}
    (hr1 : a - 1 ≤ r) (hr2 : r < b)
    (hsz : ∀ j ∈ Set.Icc (a - 1) b, f j ∈ sz ↔ j = r ∨ j = r + 1) :
    cxStaircaseZSet a b f sz = sz.erase (f (r + 1)) :=
  cxStaircaseZSet_eq_of_Icc ha f hinj (sz.erase (f (r + 1))) {r, r + 1}
    (fun j hj ↦ by simpa using hsz j hj)
    (fun _ hq ↦ ⟨fun h ↦ (Finset.mem_erase.mp h).2,
      fun h ↦ Finset.mem_erase.mpr ⟨(hq (r + 1) ⟨by omega, hr2⟩).symm, h⟩⟩)
    fun k hk ↦ by
      have hk1 := hk.1; have hk2 := hk.2
      rw [Finset.mem_erase, hsz k ⟨by omega, hk2⟩,
        show (f k ≠ f (r + 1) ∧ (k = r ∨ k = r + 1)) ↔ k = r from
          ⟨fun ⟨hne, h⟩ ↦ h.resolve_right fun he ↦ hne (congrArg f he),
           fun h ↦ ⟨fun h' ↦ by have := hinj ⟨by omega, hk2⟩ ⟨by omega, hr2⟩ h'; omega,
             Or.inl h⟩⟩,
        show Finset.Icc (a - 1) k ∩ {r, r + 1} =
            if k < r then ∅ else if k = r then {r} else {r, r + 1} by
          ext j; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases hkr : k < r
          · simp only [hkr, ↓reduceIte, Finset.notMem_empty, iff_false]
            rintro ⟨⟨_, hjk⟩, rfl | rfl⟩ <;> omega
          · by_cases hke : k = r
            · subst hke; simp only [hkr, ↓reduceIte, Finset.mem_singleton]
              exact ⟨fun ⟨⟨_, hjk⟩, hj⟩ ↦ hj.resolve_right (fun h ↦ by omega),
                fun hj ↦ ⟨⟨by omega, hj ▸ le_rfl⟩, Or.inl hj⟩⟩
            · simp only [hkr, hke, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨And.right, fun h ↦ ⟨⟨by rcases h with rfl | rfl <;> omega,
                by rcases h with rfl | rfl <;> omega⟩, h⟩⟩]
      by_cases hkr : k < r; · simp [hkr, show k ≠ r by omega]
      · by_cases hke : k = r <;> simp [hkr, hke, Finset.card_pair (by omega : r ≠ r + 1)]

lemma cxStaircaseZSet_base {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → Fin n)
    (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {sz : Finset (Fin n)}
    (hsz : ∀ j ∈ Set.Icc (a - 1) b, f j ∈ sz ↔ j = a - 1) :
    cxStaircaseZSet a b f sz = sz ∪ (Finset.Icc a b).image f :=
  cxStaircaseZSet_eq_of_Icc ha f hinj _ {a - 1} (fun j hj ↦ by simpa using hsz j hj)
    (fun q hq ↦ by simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; exact ⟨by
      rintro (h | ⟨k, hk, he⟩) <;> [exact h; exact absurd he (hq k hk)], Or.inl⟩)
    fun k hk ↦ by
      have hk1 := hk.1
      rw [show Finset.Icc (a - 1) k ∩ {a - 1} = {a - 1} by
        ext j; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨And.right, fun hj ↦ ⟨⟨hj ▸ le_rfl, hj ▸ by omega⟩, hj⟩⟩]
      simp [Finset.mem_image_of_mem f (Finset.mem_Icc.mpr hk)]

lemma cxStaircaseZSet_base_top {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (f : ℕ → Fin n) (hinj : Set.InjOn f (Set.Icc (a - 1) b)) {sz : Finset (Fin n)}
    (hsz : ∀ j ∈ Set.Icc (a - 1) b, f j ∈ sz ↔ j = a - 1 ∨ j = b) :
    cxStaircaseZSet a b f sz = sz.erase (f b) ∪ (Finset.Ico a b).image f :=
  cxStaircaseZSet_eq_of_Icc ha f hinj _ {a - 1, b} (fun j hj ↦ by simpa using hsz j hj)
    (fun q hq ↦ by
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_Ico]
      exact ⟨by rintro (⟨_, h⟩ | ⟨k, hk, he⟩) <;> [exact h; exact absurd he (hq k ⟨hk.1, hk.2.le⟩)],
        fun h ↦ Or.inl ⟨(hq b ⟨hab, le_rfl⟩).symm, h⟩⟩)
    fun k hk ↦ by
      have hk1 := hk.1; have hk2 := hk.2
      have hinter : Finset.Icc (a - 1) k ∩ {a - 1, b} =
          if k = b then {a - 1, b} else {a - 1} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        split_ifs with hkb
        · subst hkb; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨And.right, fun h ↦ ⟨⟨by rcases h with rfl | rfl <;> omega,
            by rcases h with rfl | rfl <;> omega⟩, h⟩⟩
        · simp only [Finset.mem_singleton]
          exact ⟨fun ⟨⟨_, hjk⟩, h⟩ ↦ h.resolve_right (fun hj ↦ by omega),
            fun h ↦ ⟨⟨h ▸ le_rfl, h ▸ by omega⟩, Or.inl h⟩⟩
      rw [hinter]
      by_cases hkb : k = b
      · subst hkb; simp only [↓reduceIte, Finset.card_pair (by omega : a - 1 ≠ k),
          Finset.mem_union, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_or,
          Finset.mem_image, Finset.mem_Ico]
        exact iff_of_false (fun ⟨j, hj, he⟩ ↦ by
          have hj1 := hj.1; have hj2 := hj.2
          have := hinj ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ he; omega) (by decide)
      · split_ifs; simp only [Finset.card_singleton]
        exact iff_of_true (Finset.mem_union_right _
          (Finset.mem_image_of_mem f (Finset.mem_Ico.mpr ⟨hk1, by omega⟩))) (by decide)

end PauliWordGateSetCalculus

end Papers.arxiv_2512_21436

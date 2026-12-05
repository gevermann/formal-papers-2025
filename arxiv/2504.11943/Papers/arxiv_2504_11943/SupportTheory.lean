module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11943.CycleSemiring

/-!
# Support Theory, Consistency, Basic/Compact Instances, and Splitting

Formalization of the remaining Section 2 integer-set definitions (`div(n)`, `div(N)`, `Mult(N)`),
Section 3 instance support theory (`L(A, B)`), Section 4
consistency, basic, and compact predicates, and Section 4.1 split operations and
splitting lemmas from
`2026-01-07_div_R1.tex`.

## Main declarations

- **Section 2**: `CycleSum.divisorsCard`, `CycleSum.divisorsFinsetCard`, `CycleSum.multiplesSet`.
- **Section 3**: `CycleSum.instanceSupport`,
  `CycleSum.support_subset_instanceSupport_of_mem_solutions`,
  `CycleSum.solutions_subset_restrictedCycles_instanceSupport`,
  `CycleSum.instanceSupport_example_one`–`three`.
- **Section 4**: `CycleSum.IsConsistent`, `CycleSum.solutions_eq_empty_of_not_isConsistent`,
  `CycleSum.isConsistent_of_dvd`, `CycleSum.nonempty_instanceSupport_of_isConsistent`,
  `CycleSum.size_le_size_of_isConsistent`, `CycleSum.not_isConsistent_example_one`,
  `CycleSum.isConsistent_example_two`, `CycleSum.not_isConsistent_example_three`,
  `CycleSum.IsBasic`, `CycleSum.isBasic_iff_padicValNat`,
  `CycleSum.instanceSupport_subset_divisors_finsetLcm_of_isBasic`,
  `CycleSum.card_instanceSupport_le_divisorsCard_of_isBasic`,
  `CycleSum.isConsistent_and_not_isBasic_example`, `CycleSum.isConsistent_and_isBasic_example`,
  `CycleSum.IsCompact`.
- **Section 4.1**: `CycleSum.IsSplit`, `CycleSum.IsConsistentSplit`, `CycleSum.IsPerfectSplit`,
  `CycleSum.image₂_add_solutions_subset_of_isSplit`,
  `CycleSum.solCount_eq_mul_of_isPerfectSplit_of_disjoint`,
  `CycleSum.isConsistentSplit_and_isPerfectSplit_of_disjoint`, `CycleSum.filterByPadicVal`,
  `CycleSum.exists_witness_not_isBasic`, `CycleSum.splitByPadicVal_spec`,
  `CycleSum.splitByPadicVal_consistent_spec`, `CycleSum.splitByPadicVal_union_spec`,
  `CycleSum.exists_perfect_split_of_not_isBasic_of_isCompact`,
  `CycleSum.exists_consistent_perfect_split_of_not_isBasic_of_isCompact`,
  `CycleSum.split_example_spec`.

## Source correspondence

- Section 2 (`lines 396-400`): `CycleSum.divisorsCard`, `CycleSum.divisorsFinsetCard`,
  `CycleSum.multiplesSet`.
- Section 3 (`lines 459-485`): `CycleSum.instanceSupport` (`L(A, B)`),
  `\label{eq:support}`.
- Section 4 (`lines 565-601, 788`): `CycleSum.IsConsistent`, `CycleSum.IsBasic`,
  `CycleSum.isBasic_iff_padicValNat`, `CycleSum.IsCompact`.
- Section 4.1 (`lines 681-780`): `CycleSum.IsSplit`, `CycleSum.IsConsistentSplit`,
  `CycleSum.IsPerfectSplit`, `eq. (2)`,
  `\label{ex:split}`.

## Formalization Notes

- **Section 4 (`lines 594-601`)**: `(C_2 + C_6, C_{12})` and `(C_5 + C_6, C_6 + C_{15})` are
  claimed consistent, but `|B| / |A| = 1` forces `L(A, B) = ∅`, so neither is consistent
  (`not_isConsistent_cycle_two_add_cycle_six_cycle_twelve`,
  `not_isConsistent_cycle_five_add_cycle_six_cycle_six_add_cycle_fifteen`). Scaling target
  multiplicities (`8 • cycle 12`, `3 • cycle 6 + cycle 15`) restores consistency
  (`isConsistent_and_not_isBasic_example`, `isConsistent_and_isBasic_example`).
- **Section 4.1 (`lines 731-737`)**: the proof assumes
  `x ≤ |B| / |A|` implies `x ≤ |B_i| / |A|`. Consequently `IsConsistentSplit` and
  `L(A, B₁) ∪ L(A, B₂) = L(A, B)` fail in general (`not_isConsistentSplit_splitByPadicVal_example`
  on `(C_6, 2 C_6 + C_{12})`; `not_exists_consistentSplit_splitByPadicVal` on
  `(C_6, 4 C_{12} + C_{18})`). Unconditionally `IsSplit`, `IsPerfectSplit`, disjointness,
  `L(A, B₁) ∪ L(A, B₂) ⊆ L(A, B)`, and `p ∣ L(A, B₁)` hold (`splitByPadicVal_spec`); adding
  `A ∣ B` repairs `IsConsistentSplit` (`splitByPadicVal_consistent_spec`), and adding the split
  size bound repairs `L(A, B₁) ∪ L(A, B₂) = L(A, B)` (`splitByPadicVal_union_spec`).
- **Section 4.1 (`line 755`)**: `L(C_6, 3 C_6) = {1, 2, 3}` rather than
  `{1, 2, 3, 6}` since `6 > 3 = |3 C_6| / |C_6|` (`not_mem_instanceSupport_split_example_six`).
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

/-! ### Section 2: Remaining Integer-Set Operations -/

/-- Number $\mathrm{div}(n) = |\mathrm{Div}(n)|$ of positive divisors of `n`. -/
def divisorsCard (n : ℕ) : ℕ := n.divisors.card

/-- Explicit definition of `divisorsCard n`. -/
theorem divisorsCard_def (n : ℕ) : divisorsCard n = n.divisors.card := rfl

/-- Number $\mathrm{div}(N) = |\mathrm{Div}(N)|$ of positive divisors of elements of `I`. -/
def divisorsFinsetCard (I : Finset ℕ) : ℕ := (divisorsFinset I).card

/-- Explicit definition of `divisorsFinsetCard I`. -/
theorem divisorsFinsetCard_def (I : Finset ℕ) :
    divisorsFinsetCard I = (divisorsFinset I).card := rfl

/-- Set $\mathrm{Mult}(N) = \{m > 0 : \exists n \in N, n \mid m\}$ of positive multiples of
elements of `I`. -/
def multiplesSet (I : Finset ℕ) : Set ℕ := {m | 0 < m ∧ ∃ n ∈ I, n ∣ m}

/-- Membership in `multiplesSet I`. -/
@[simp]
theorem mem_multiplesSet {I : Finset ℕ} {m : ℕ} :
    m ∈ multiplesSet I ↔ 0 < m ∧ ∃ n ∈ I, n ∣ m := Iff.rfl

/-! ### Private Arithmetic and Support Helpers -/

private lemma size_nsmul_eq (n : ℕ) (A : CycleSum) : (n • A).size = n * A.size := by
  rw [map_nsmul, smul_eq_mul]

private lemma lcmFinset_mono {I I' J J' : Finset ℕ} (hI : I ⊆ I') (hJ : J ⊆ J') :
    lcmFinset I J ⊆ lcmFinset I' J' := by
  intro m hm
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_lcmFinset.mp hm
  exact mem_lcmFinset.mpr ⟨i, hI hi, j, hJ hj, rfl⟩

private lemma lcmFinset_union_right (I J₁ J₂ : Finset ℕ) :
    lcmFinset I (J₁ ∪ J₂) = lcmFinset I J₁ ∪ lcmFinset I J₂ := by
  ext m
  simp only [mem_lcmFinset, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, j, hj | hj, rfl⟩
    · exact Or.inl ⟨i, hi, j, hj, rfl⟩
    · exact Or.inr ⟨i, hi, j, hj, rfl⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨i, hi, j, Or.inl hj, rfl⟩
    · exact ⟨i, hi, j, Or.inr hj, rfl⟩

private lemma lcmFinset_singleton_subset_iff {a x : ℕ} {S : Finset ℕ} :
    lcmFinset {a} {x} ⊆ S ↔ Nat.lcm a x ∈ S := by
  constructor
  · intro h
    exact h (mem_lcmFinset.mpr
      ⟨a, Finset.mem_singleton_self a, x, Finset.mem_singleton_self x, rfl⟩)
  · intro h m hm
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_lcmFinset.mp hm
    rwa [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

private lemma eq_of_union_eq_union_of_subset_of_disjoint {α : Type*} [DecidableEq α]
    {s₁ s₂ t₁ t₂ : Finset α} (h1 : s₁ ⊆ t₁) (h2 : s₂ ⊆ t₂)
    (heq : s₁ ∪ s₂ = t₁ ∪ t₂) (hdisj : Disjoint t₁ t₂) : s₁ = t₁ ∧ s₂ = t₂ := by
  refine ⟨Finset.Subset.antisymm h1 fun x hx ↦ ?_, Finset.Subset.antisymm h2 fun x hx ↦ ?_⟩
  · rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_left t₂ hx) with hx1 | hx2
    · exact hx1
    · exact False.elim ((Finset.disjoint_left.mp hdisj hx) (h2 hx2))
  · rcases Finset.mem_union.mp (heq ▸ Finset.mem_union_right t₁ hx) with hx1 | hx2
    · exact False.elim ((Finset.disjoint_right.mp hdisj hx) (h1 hx1))
    · exact hx2

private lemma eq_of_add_eq_add_of_support_subset_of_disjoint
    {S₁ S₂ : Finset ℕ} {U₁ U₂ V₁ V₂ : CycleSum}
    (hU1 : U₁.support ⊆ S₁) (hV1 : V₁.support ⊆ S₁)
    (hU2 : U₂.support ⊆ S₂) (hV2 : V₂.support ⊆ S₂)
    (heq : U₁ + U₂ = V₁ + V₂) (hdisj : Disjoint S₁ S₂) : U₁ = V₁ ∧ U₂ = V₂ := by
  have h1 : U₁ = V₁ := by
    apply ext_coeff_all; intro l
    have hc : U₁.coeff l + U₂.coeff l = V₁.coeff l + V₂.coeff l := by
      rw [← coeff_add, ← coeff_add, heq]
    by_cases hl : l ∈ S₁
    · have hl2 : l ∉ S₂ := Finset.disjoint_left.mp hdisj hl
      have hu2 : U₂.coeff l = 0 := coeff_eq_zero_of_notMem_support fun h ↦ hl2 (hU2 h)
      have hv2 : V₂.coeff l = 0 := coeff_eq_zero_of_notMem_support fun h ↦ hl2 (hV2 h)
      omega
    · have hu1 : U₁.coeff l = 0 := coeff_eq_zero_of_notMem_support fun h ↦ hl (hU1 h)
      have hv1 : V₁.coeff l = 0 := coeff_eq_zero_of_notMem_support fun h ↦ hl (hV1 h)
      omega
  refine ⟨h1, ?_⟩
  rw [h1] at heq
  exact add_left_cancel heq

private lemma coeff_sum {α : Type*} (s : Finset α) (f : α → CycleSum) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_cycle_ne {a b : ℕ} (h : b ≠ a) : (cycle a).coeff b = 0 := by
  rw [coeff_cycle]; split_ifs with hc
  · exact absurd hc.2 h
  · rfl

private lemma eq_sum_coeff_smul_cycle {X : CycleSum} {S : Finset ℕ} (hS : X.support ⊆ S) :
    X = ∑ l ∈ S, X.coeff l • cycle l := by
  classical
  apply ext_coeff; intro m hm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  rw [coeff_sum]
  have hterm : ∀ l ∈ S, (X.coeff l • cycle l).coeff m = if l = m then X.coeff m else 0 := by
    intro l _
    by_cases hlm : l = m
    · subst hlm
      rw [coeff_nsmul, coeff_cycle_self hmpos, mul_one]; simp only [↓reduceIte]
    · rw [coeff_nsmul, coeff_cycle_ne (Ne.symm hlm), mul_zero]; simp only [hlm, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmS
  · rfl
  · exact coeff_eq_zero_of_notMem_support fun h ↦ hmS (hS h)

private lemma padicValNat_eq_of_eq_pow_mul {p : ℕ} (k m : ℕ) {n : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hndvd : ¬ p ∣ m) (heq : p ^ k * m = n) : padicValNat p n = k := by
  subst heq
  rw [Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hm k,
    multiplicity_eq_zero_of_not_dvd hndvd, zero_add]

private lemma padicValNat_lcm {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (Nat.lcm a b) = max (padicValNat p a) (padicValNat p b) := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_lcm ha hb]
  rfl

private lemma dvd_of_one_le_padicValNat {p n : ℕ} (hp : p.Prime) (h : 1 ≤ padicValNat p n) :
    p ∣ n := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def n hp] at h
  exact Nat.dvd_of_factorization_pos (by omega)

private lemma isInstance_of_size_pos {A B : CycleSum} (hA : 0 < A.size) (hB : 0 < B.size) :
    IsInstance A B :=
  isInstance_iff.mpr ⟨fun h ↦ by simp [h] at hA, fun h ↦ by simp [h] at hB⟩

/-! ### Section 3: Instance Support and Solution Support Inclusion -/

/-- Support $L(A, B) = \{1 \le x \le |B|/|A| : L(A) \lor \{x\} \subseteq L(B)\}$ of an instance
$(A, B)$. -/
noncomputable def instanceSupport (A B : CycleSum) : Finset ℕ :=
  (Finset.Icc 1 (B.size / A.size)).filter fun x ↦ lcmFinset A.support {x} ⊆ B.support

/-- Explicit definition of `instanceSupport A B`. -/
theorem instanceSupport_def (A B : CycleSum) :
    instanceSupport A B =
      (Finset.Icc 1 (B.size / A.size)).filter fun x ↦ lcmFinset A.support {x} ⊆ B.support := rfl

/-- Membership in `instanceSupport A B`. -/
@[simp]
theorem mem_instanceSupport {A B : CycleSum} {x : ℕ} :
    x ∈ instanceSupport A B ↔
      1 ≤ x ∧ x ≤ B.size / A.size ∧ lcmFinset A.support {x} ⊆ B.support := by
  simp only [instanceSupport, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Every element of `instanceSupport A B` is positive. -/
theorem pos_of_mem_instanceSupport {A B : CycleSum} {x : ℕ}
    (hx : x ∈ instanceSupport A B) : 0 < x := (mem_instanceSupport.mp hx).1

/-- Every element of `instanceSupport A B` is at most `instanceSize A B`. -/
theorem le_instanceSize_of_mem_instanceSupport {A B : CycleSum} {x : ℕ}
    (hx : x ∈ instanceSupport A B) : x ≤ instanceSize A B := by
  rw [instanceSize_def]; exact (mem_instanceSupport.mp hx).2.1

/-- For every `x ∈ instanceSupport A B`, `L(A) ∨ {x} ⊆ L(B)`. -/
theorem lcmFinset_singleton_subset_of_mem_instanceSupport {A B : CycleSum} {x : ℕ}
    (hx : x ∈ instanceSupport A B) : lcmFinset A.support {x} ⊆ B.support :=
  (mem_instanceSupport.mp hx).2.2

/-- Overall support inclusion $L(A) \lor L(A, B) \subseteq L(B)$. -/
theorem lcmFinset_support_instanceSupport_subset (A B : CycleSum) :
    lcmFinset A.support (instanceSupport A B) ⊆ B.support := by
  intro l hl
  obtain ⟨a, ha, x, hx, rfl⟩ := mem_lcmFinset.mp hl
  exact lcmFinset_singleton_subset_of_mem_instanceSupport hx
    (mem_lcmFinset.mpr ⟨a, ha, x, Finset.mem_singleton_self x, rfl⟩)

private lemma instanceSupport_cycle_eq_filter (a : ℕ) (ha : 0 < a) (B : CycleSum)
    (n : ℕ) (hn : B.size / a = n) (S : Finset ℕ) (hS : B.support = S) :
    instanceSupport (cycle a) B = (Finset.Icc 1 n).filter (fun x ↦ Nat.lcm a x ∈ S) := by
  ext x
  rw [mem_instanceSupport, size_cycle, hn, support_cycle_pos ha, hS,
    lcmFinset_singleton_subset_iff, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Instance support calculation: $L(C_6, C_6 + C_{12}) = \{1, 2, 3\}$. -/
theorem instanceSupport_example_one :
    instanceSupport (cycle 6) (cycle 6 + cycle 12) = {1, 2, 3} := by
  rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 3
    (by simp [size.map_add, size_cycle]) {6, 12}
    (by rw [support_add, support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl)]
  decide

/-- Instance support calculation: $L(C_6, 3C_6 + 8C_{12}) = \{1, 2, 3, 4, 6, 12\}$. -/
theorem instanceSupport_example_two :
    instanceSupport (cycle 6) (3 • cycle 6 + 8 • cycle 12) = {1, 2, 3, 4, 6, 12} := by
  rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 19
    (by simp only [size.map_add, size_nsmul_eq, size_cycle]; rfl) {6, 12}
    (by
      rw [support_add, support_nsmul_pos (by decide), support_nsmul_pos (by decide),
        support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl)]
  decide

/-- Instance support calculation: $L(C_6, 6C_5 + C_6) = \{1, 2, 3, 6\}$. -/
theorem instanceSupport_example_three :
    instanceSupport (cycle 6) (6 • cycle 5 + cycle 6) = {1, 2, 3, 6} := by
  rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 6
    (by simp only [size.map_add, size_nsmul_eq, size_cycle]; rfl) {5, 6}
    (by
      rw [support_add, support_nsmul_pos (by decide),
        support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl)]
  decide

/-- Support bound on solutions: if $A \ne 0$ and $X \in \mathrm{sol}(A, B)$, then
$L(X) \subseteq L(A, B)$. -/
theorem support_subset_instanceSupport_of_mem_solutions {A B X : CycleSum} (hA : A ≠ 0)
    (hX : X ∈ solutions A B) : X.support ⊆ instanceSupport A B := by
  have hmul : A * X = B := (mem_solutions_iff hA).mp hX
  have hsize : X.size = B.size / A.size := (size_eq_div_of_mem_solutions hA hX).1
  intro x hx
  rw [mem_instanceSupport]
  refine ⟨pos_of_mem_support hx, hsize ▸ le_size_of_mem_support hx, ?_⟩
  rw [← hmul, support_mul]
  exact lcmFinset_mono Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hx)

/-- Every solution to $AX = B$ ($A \ne 0$) belongs to `restrictedCycles` on
`instanceSupport A B`. -/
theorem solutions_subset_restrictedCycles_instanceSupport {A B : CycleSum} (hA : A ≠ 0) :
    solutions A B ⊆ restrictedCycles (B.size / A.size) (instanceSupport A B) := fun _ hX ↦
  mem_restrictedCycles.mpr
    ⟨(size_eq_div_of_mem_solutions hA hX).1, support_subset_instanceSupport_of_mem_solutions hA hX⟩

/-! ### Section 4: Consistency, Basic Instances, and Compactness -/

/-- An instance $(A, B)$ is consistent if it is nonempty and $L(A) \lor L(A, B) = L(B)$. -/
def IsConsistent (A B : CycleSum) : Prop :=
  IsInstance A B ∧ lcmFinset A.support (instanceSupport A B) = B.support

/-- Characterization of `IsConsistent A B`. -/
theorem isConsistent_iff {A B : CycleSum} :
    IsConsistent A B ↔ IsInstance A B ∧ lcmFinset A.support (instanceSupport A B) = B.support :=
  Iff.rfl

/-- Non-consistent instances have no solutions. -/
theorem solutions_eq_empty_of_not_isConsistent {A B : CycleSum} (hinst : IsInstance A B)
    (hnc : ¬ IsConsistent A B) : solutions A B = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro X hX
  have hA : A ≠ 0 := (isInstance_iff.mp hinst).1
  have hmul : A * X = B := (mem_solutions_iff hA).mp hX
  apply hnc
  rw [isConsistent_iff]
  have hsub : B.support ⊆ lcmFinset A.support (instanceSupport A B) := by
    conv_lhs => rw [← hmul, support_mul]
    exact lcmFinset_mono Finset.Subset.rfl (support_subset_instanceSupport_of_mem_solutions hA hX)
  exact ⟨hinst, Finset.Subset.antisymm (lcmFinset_support_instanceSupport_subset A B) hsub⟩

/-- Any instance $(A, B)$ with $A \mid B$ is consistent. -/
theorem isConsistent_of_dvd {A B : CycleSum} (hinst : IsInstance A B) (hdvd : A ∣ B) :
    IsConsistent A B := by
  by_contra hnc
  have hne : (solutions A B).Nonempty :=
    (dvd_iff_solutions_nonempty (isInstance_iff.mp hinst).1).mp hdvd
  rw [solutions_eq_empty_of_not_isConsistent hinst hnc] at hne
  exact Finset.not_nonempty_empty hne

/-- A consistent instance has nonempty `instanceSupport A B`. -/
theorem nonempty_instanceSupport_of_isConsistent {A B : CycleSum} (hc : IsConsistent A B) :
    (instanceSupport A B).Nonempty := by
  obtain ⟨hinst, heq⟩ := isConsistent_iff.mp hc
  obtain ⟨b, hb⟩ := nonempty_support_of_ne_zero (isInstance_iff.mp hinst).2
  rw [← heq] at hb
  obtain ⟨_, _, x, hx, _⟩ := mem_lcmFinset.mp hb
  exact ⟨x, hx⟩

/-- Every consistent instance satisfies $|A| \le |B|$. -/
theorem size_le_size_of_isConsistent {A B : CycleSum} (hc : IsConsistent A B) :
    A.size ≤ B.size := by
  obtain ⟨x, hx⟩ := nonempty_instanceSupport_of_isConsistent hc
  have hpos : 0 < x := pos_of_mem_instanceSupport hx
  have hle : x ≤ B.size / A.size := by
    rw [← instanceSize_def]; exact le_instanceSize_of_mem_instanceSupport hx
  have hA : A ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).1
  have hApos : 0 < A.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA)
  simpa using (Nat.le_div_iff_mul_le hApos).mp (le_trans hpos hle)

private lemma not_isConsistent_of_instanceSupport_eq_empty {A B : CycleSum} {b : ℕ}
    (hb : b ∈ B.support) (hL : instanceSupport A B = ∅) : ¬ IsConsistent A B := by
  intro hc
  have hmem : b ∈ lcmFinset A.support ∅ := hL ▸ (isConsistent_iff.mp hc).2 ▸ hb
  obtain ⟨_, _, _, h0, _⟩ := mem_lcmFinset.mp hmem
  exact Finset.notMem_empty _ h0

/-- $(C_6, C_6 + C_{12})$ is not consistent. -/
theorem not_isConsistent_example_one :
    ¬ IsConsistent (cycle 6) (cycle 6 + cycle 12) := by
  rw [isConsistent_iff, instanceSupport_example_one]
  intro ⟨_, heq⟩
  have hmem : (12 : ℕ) ∈ lcmFinset (cycle 6).support {1, 2, 3} := by
    rw [heq, support_add, support_cycle_pos (by decide), support_cycle_pos (by decide)]; decide
  rw [support_cycle_pos (by decide)] at hmem
  exact absurd hmem (by decide)

/-- $(C_6, 3C_6 + 8C_{12})$ is consistent. -/
theorem isConsistent_example_two :
    IsConsistent (cycle 6) (3 • cycle 6 + 8 • cycle 12) := by
  rw [isConsistent_iff, instanceSupport_example_two]
  refine ⟨isInstance_of_size_pos (by simp [size_cycle])
    (by simp only [size.map_add, size_nsmul_eq, size_cycle]; decide), ?_⟩
  rw [support_cycle_pos (by decide), support_add, support_nsmul_pos (by decide),
    support_nsmul_pos (by decide), support_cycle_pos (by decide), support_cycle_pos (by decide)]
  decide

/-- $(C_6, 6C_5 + C_6)$ is not consistent. -/
theorem not_isConsistent_example_three :
    ¬ IsConsistent (cycle 6) (6 • cycle 5 + cycle 6) := by
  rw [isConsistent_iff, instanceSupport_example_three]
  intro ⟨_, heq⟩
  have hmem : (5 : ℕ) ∈ lcmFinset (cycle 6).support {1, 2, 3, 6} := by
    rw [heq, support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; decide
  rw [support_cycle_pos (by decide)] at hmem
  exact absurd hmem (by decide)

/-- An instance $(A, B)$ is basic if it is nonempty and every $b \in L(B)$ divides $\lcm L(A)$. -/
def IsBasic (A B : CycleSum) : Prop :=
  IsInstance A B ∧ ∀ b ∈ B.support, b ∣ finsetLcm A.support

/-- Characterization of `IsBasic A B`. -/
theorem isBasic_iff {A B : CycleSum} :
    IsBasic A B ↔ IsInstance A B ∧ ∀ b ∈ B.support, b ∣ finsetLcm A.support := Iff.rfl

private lemma exists_pow_dvd_of_dvd_finsetLcm {I : Finset ℕ} (hI : ∀ a ∈ I, 0 < a)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hdvd : p ^ k ∣ finsetLcm I) :
    ∃ a ∈ I, p ^ k ∣ a := by
  induction I using Finset.induction with
  | empty =>
    rw [finsetLcm_empty] at hdvd
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    have hle : p ^ k ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  | insert a s _ ih =>
    have ha0 : a ≠ 0 := (hI a (Finset.mem_insert_self a s)).ne'
    have hs_pos : ∀ i ∈ s, 0 < i := fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
    have hs0 : finsetLcm s ≠ 0 := (finsetLcm_pos hs_pos).ne'
    have hlcm : finsetLcm (insert a s) = Nat.lcm a (finsetLcm s) := Finset.lcm_insert
    rw [hlcm] at hdvd
    have hfac : k ≤ (Nat.lcm a (finsetLcm s)).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hs0)).mp hdvd
    rw [Nat.factorization_lcm ha0 hs0] at hfac
    rcases le_max_iff.mp hfac with ha_le | hs_le
    · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization ha0).mpr ha_le⟩
    · obtain ⟨i, his, hid⟩ := ih hs_pos ((hp.pow_dvd_iff_le_factorization hs0).mpr hs_le)
      exact ⟨i, Finset.mem_insert_of_mem his, hid⟩

/-- $p$-adic valuation characterization of `IsBasic A B`. -/
theorem isBasic_iff_padicValNat {A B : CycleSum} :
    IsBasic A B ↔ IsInstance A B ∧
      ∀ p : ℕ, p.Prime → ∀ b ∈ B.support, ∃ a ∈ A.support, padicValNat p b ≤ padicValNat p a := by
  rw [isBasic_iff]
  refine and_congr_right fun hinst ↦ ?_
  have hA0 : A ≠ 0 := (isInstance_iff.mp hinst).1
  have hlcm_pos : 0 < finsetLcm A.support := finsetLcm_pos fun a ha ↦ pos_of_mem_support ha
  constructor
  · intro hbasic p hp b hb
    by_cases hk0 : multiplicity p b = 0
    · obtain ⟨a, ha⟩ := nonempty_support_of_ne_zero hA0
      exact ⟨a, ha, by rw [Nat.padicValNat_def, hk0]; exact Nat.zero_le _⟩
    · have hk1 : 1 ≤ multiplicity p b := Nat.one_le_iff_ne_zero.mpr hk0
      obtain ⟨a, ha, hpow_a⟩ := exists_pow_dvd_of_dvd_finsetLcm (fun a ha ↦ pos_of_mem_support ha)
        hp hk1 (dvd_trans (pow_multiplicity_dvd p b) (hbasic b hb))
      refine ⟨a, ha, ?_⟩
      rw [Nat.padicValNat_def, Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (pos_of_mem_support ha).ne').mp hpow_a
  · intro hpadic b hb
    have hb0 : b ≠ 0 := (pos_of_mem_support hb).ne'
    rw [← Nat.factorization_prime_le_iff_dvd hb0 hlcm_pos.ne']
    intro p hp
    obtain ⟨a, ha, hle⟩ := hpadic p hp b hb
    have ha_le : a.factorization p ≤ (finsetLcm A.support).factorization p :=
      (Nat.factorization_le_iff_dvd (pos_of_mem_support ha).ne' hlcm_pos.ne').mpr
        (dvd_finsetLcm ha) p
    rw [Nat.factorization_def b hp, ← Nat.padicValNat_def]
    rw [Nat.factorization_def a hp, ← Nat.padicValNat_def] at ha_le
    exact le_trans hle ha_le

/-- For a basic instance $(A, B)$, $L(A, B) \subseteq \mathrm{Div}(\lcm L(A))$. -/
theorem instanceSupport_subset_divisors_finsetLcm_of_isBasic {A B : CycleSum} (hb : IsBasic A B) :
    instanceSupport A B ⊆ (finsetLcm A.support).divisors := by
  obtain ⟨hinst, hbasic⟩ := isBasic_iff.mp hb
  obtain ⟨a, ha⟩ := nonempty_support_of_ne_zero (isInstance_iff.mp hinst).1
  have hlcm_ne : finsetLcm A.support ≠ 0 :=
    (finsetLcm_pos fun i hi ↦ pos_of_mem_support hi).ne'
  intro x hx
  have hlcm_mem := lcmFinset_singleton_subset_of_mem_instanceSupport hx
    (mem_lcmFinset.mpr ⟨a, ha, x, Finset.mem_singleton_self x, rfl⟩)
  exact Nat.mem_divisors.mpr
    ⟨dvd_trans (Nat.dvd_lcm_right a x) (hbasic (Nat.lcm a x) hlcm_mem), hlcm_ne⟩

/-- Cardinality bound for basic instances: $|L(A, B)| \le \mathrm{div}(\lcm L(A))$. -/
theorem card_instanceSupport_le_divisorsCard_of_isBasic {A B : CycleSum} (hb : IsBasic A B) :
    (instanceSupport A B).card ≤ divisorsCard (finsetLcm A.support) := by
  rw [divisorsCard_def]
  exact Finset.card_le_card (instanceSupport_subset_divisors_finsetLcm_of_isBasic hb)

private lemma support_cycle_two_add_cycle_six : (cycle 2 + cycle 6).support = {2, 6} := by
  rw [support_add, support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl

private lemma support_cycle_five_add_cycle_six : (cycle 5 + cycle 6).support = {5, 6} := by
  rw [support_add, support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl

/-- Counterexample: $(C_2 + C_6, C_{12})$ has $|C_{12}| / |C_2 + C_6| = 1$, so
$L(C_2 + C_6, C_{12}) = \emptyset$ and it is neither consistent nor basic. -/
theorem not_isConsistent_cycle_two_add_cycle_six_cycle_twelve :
    ¬ IsConsistent (cycle 2 + cycle 6) (cycle 12) ∧
      ¬ IsBasic (cycle 2 + cycle 6) (cycle 12) := by
  have hsuppA := support_cycle_two_add_cycle_six
  have hsuppB : (cycle 12).support = {12} := support_cycle_pos (by decide)
  have hL : instanceSupport (cycle 2 + cycle 6) (cycle 12) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_instanceSupport, size.map_add, size_cycle, size_cycle, size_cycle] at hx
    have hx1 : x = 1 := by omega
    subst hx1
    have h2 : Nat.lcm 2 1 ∈ (cycle 12).support :=
      hx.2.2 (mem_lcmFinset.mpr ⟨2, by rw [hsuppA]; decide, 1, Finset.mem_singleton_self 1, rfl⟩)
    rw [hsuppB] at h2
    exact absurd h2 (by decide)
  refine ⟨not_isConsistent_of_instanceSupport_eq_empty (hsuppB ▸ Finset.mem_singleton_self 12) hL,
    fun hb ↦ ?_⟩
  have h12 : (12 : ℕ) ∣ finsetLcm ({2, 6} : Finset ℕ) :=
    hsuppA ▸ (isBasic_iff.mp hb).2 12 (hsuppB ▸ Finset.mem_singleton_self 12)
  exact absurd h12 (by decide)

/-- Counterexample: $(C_5 + C_6, C_6 + C_{15})$ has $|C_6 + C_{15}| / |C_5 + C_6| = 1$, so
$L(C_5 + C_6, C_6 + C_{15}) = \emptyset$ and it is basic but not consistent. -/
theorem not_isConsistent_cycle_five_add_cycle_six_cycle_six_add_cycle_fifteen :
    ¬ IsConsistent (cycle 5 + cycle 6) (cycle 6 + cycle 15) ∧
      IsBasic (cycle 5 + cycle 6) (cycle 6 + cycle 15) := by
  have hsuppA := support_cycle_five_add_cycle_six
  have hsuppB : (cycle 6 + cycle 15).support = {6, 15} := by
    rw [support_add, support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl
  have hL : instanceSupport (cycle 5 + cycle 6) (cycle 6 + cycle 15) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [mem_instanceSupport, size.map_add, size_cycle] at hx
    have hx1 : x = 1 := by omega
    subst hx1
    have h5 : Nat.lcm 5 1 ∈ (cycle 6 + cycle 15).support :=
      hx.2.2 (mem_lcmFinset.mpr ⟨5, by rw [hsuppA]; decide, 1, Finset.mem_singleton_self 1, rfl⟩)
    rw [hsuppB] at h5
    exact absurd h5 (by decide)
  have h6 : (6 : ℕ) ∈ (cycle 6 + cycle 15).support :=
    hsuppB ▸ (by decide : (6 : ℕ) ∈ ({6, 15} : Finset ℕ))
  refine ⟨not_isConsistent_of_instanceSupport_eq_empty h6 hL, ?_⟩
  rw [isBasic_iff]
  refine ⟨isInstance_of_size_pos (by simp [size.map_add, size_cycle])
    (by simp [size.map_add, size_cycle]), fun b hb ↦ ?_⟩
  rw [hsuppB, Finset.mem_insert, Finset.mem_singleton] at hb
  rw [hsuppA]
  rcases hb with rfl | rfl <;> decide

/-- Scaling $C_{12}$ to $8 C_{12}$ gives a consistent non-basic instance $(C_2 + C_6, 8 C_{12})$
with $L(8 C_{12}) = \{12\}$. -/
theorem isConsistent_and_not_isBasic_example :
    IsConsistent (cycle 2 + cycle 6) (8 • cycle 12) ∧
      ¬ IsBasic (cycle 2 + cycle 6) (8 • cycle 12) := by
  have hsuppA := support_cycle_two_add_cycle_six
  have hsuppB : (8 • cycle 12).support = {12} := by
    rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)]
  have h12 : (12 : ℕ) ∈ instanceSupport (cycle 2 + cycle 6) (8 • cycle 12) := by
    simp only [mem_instanceSupport, size.map_add, size_nsmul_eq, size_cycle]
    refine ⟨by decide, by decide, fun m hm ↦ ?_⟩
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_lcmFinset.mp hm
    rw [hsuppA, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_singleton.mp hx, hsuppB]
    rcases ha with rfl | rfl <;> decide
  refine ⟨⟨isInstance_of_size_pos (by simp [size.map_add, size_cycle])
    (by simp only [size_nsmul_eq, size_cycle]; decide), ?_⟩, fun hb ↦ ?_⟩
  · refine Finset.Subset.antisymm (lcmFinset_support_instanceSupport_subset _ _) fun b hb ↦ ?_
    rw [hsuppB, Finset.mem_singleton] at hb; subst hb
    exact mem_lcmFinset.mpr ⟨2, by rw [hsuppA]; decide, 12, h12, by decide⟩
  · have hfail : (12 : ℕ) ∣ finsetLcm ({2, 6} : Finset ℕ) :=
      hsuppA ▸ (isBasic_iff.mp hb).2 12 (hsuppB ▸ Finset.mem_singleton_self 12)
    exact absurd hfail (by decide)

/-- Scaling $C_6 + C_{15}$ to $3 C_6 + C_{15} = (C_5 + C_6) C_3$ gives a consistent basic instance
$(C_5 + C_6, 3 C_6 + C_{15})$ with $L(3 C_6 + C_{15}) = \{6, 15\}$. -/
theorem isConsistent_and_isBasic_example :
    IsConsistent (cycle 5 + cycle 6) (3 • cycle 6 + cycle 15) ∧
      IsBasic (cycle 5 + cycle 6) (3 • cycle 6 + cycle 15) := by
  have hsuppA := support_cycle_five_add_cycle_six
  have hsuppB : (3 • cycle 6 + cycle 15).support = {6, 15} := by
    rw [support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; rfl
  have h3 : (3 : ℕ) ∈ instanceSupport (cycle 5 + cycle 6) (3 • cycle 6 + cycle 15) := by
    simp only [mem_instanceSupport, size.map_add, size_nsmul_eq, size_cycle]
    refine ⟨by decide, by decide, fun m hm ↦ ?_⟩
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_lcmFinset.mp hm
    rw [hsuppA, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_singleton.mp hx, hsuppB]
    rcases ha with rfl | rfl <;> decide
  have hinst : IsInstance (cycle 5 + cycle 6) (3 • cycle 6 + cycle 15) :=
    isInstance_of_size_pos (by simp [size.map_add, size_cycle])
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; decide)
  refine ⟨⟨hinst, Finset.Subset.antisymm (lcmFinset_support_instanceSupport_subset _ _) ?_⟩, ?_⟩
  · intro b hb
    rw [hsuppB, Finset.mem_insert, Finset.mem_singleton] at hb
    rw [mem_lcmFinset]
    rcases hb with rfl | rfl
    · exact ⟨6, by rw [hsuppA]; decide, 3, h3, by decide⟩
    · exact ⟨5, by rw [hsuppA]; decide, 3, h3, by decide⟩
  · rw [isBasic_iff]
    refine ⟨hinst, fun b hb ↦ ?_⟩
    rw [hsuppB, Finset.mem_insert, Finset.mem_singleton] at hb
    rw [hsuppA]
    rcases hb with rfl | rfl <;> decide

/-- An instance $(A, B)$ is compact if it is nonempty and $\gcd L(A, B) = 1$. -/
def IsCompact (A B : CycleSum) : Prop :=
  IsInstance A B ∧ finsetGcd (instanceSupport A B) = 1

/-- Characterization of `IsCompact A B`. -/
theorem isCompact_iff {A B : CycleSum} :
    IsCompact A B ↔ IsInstance A B ∧ finsetGcd (instanceSupport A B) = 1 := Iff.rfl

/-! ### Section 4.1: Split Operations and Lemmas -/

/-- A pair $(A, B_1), (A, B_2)$ is a split of $(A, B)$ if both are nonempty instances and
$B = B_1 + B_2$. -/
def IsSplit (A B B₁ B₂ : CycleSum) : Prop :=
  IsInstance A B₁ ∧ IsInstance A B₂ ∧ B = B₁ + B₂

/-- Characterization of `IsSplit A B B₁ B₂`. -/
theorem isSplit_iff {A B B₁ B₂ : CycleSum} :
    IsSplit A B B₁ B₂ ↔ IsInstance A B₁ ∧ IsInstance A B₂ ∧ B = B₁ + B₂ := Iff.rfl

/-- A split $(A, B_1), (A, B_2)$ is consistent if both $(A, B_1)$ and $(A, B_2)$ are consistent. -/
def IsConsistentSplit (A B B₁ B₂ : CycleSum) : Prop :=
  IsSplit A B B₁ B₂ ∧ IsConsistent A B₁ ∧ IsConsistent A B₂

/-- Characterization of `IsConsistentSplit A B B₁ B₂`. -/
theorem isConsistentSplit_iff {A B B₁ B₂ : CycleSum} :
    IsConsistentSplit A B B₁ B₂ ↔
      IsSplit A B B₁ B₂ ∧ IsConsistent A B₁ ∧ IsConsistent A B₂ := Iff.rfl

/-- A split $(A, B_1), (A, B_2)$ is perfect if $\mathrm{sol}(A, B) = \mathrm{sol}(A, B_1) +
\mathrm{sol}(A, B_2)$. -/
def IsPerfectSplit (A B B₁ B₂ : CycleSum) : Prop :=
  IsSplit A B B₁ B₂ ∧ solutions A B = Finset.image₂ (· + ·) (solutions A B₁) (solutions A B₂)

/-- Characterization of `IsPerfectSplit A B B₁ B₂`. -/
theorem isPerfectSplit_iff {A B B₁ B₂ : CycleSum} :
    IsPerfectSplit A B B₁ B₂ ↔
      IsSplit A B B₁ B₂ ∧ solutions A B = Finset.image₂ (· + ·) (solutions A B₁) (solutions A B₂) :=
  Iff.rfl

/-- Sums of solutions to a split are solutions to the full instance. -/
theorem image₂_add_solutions_subset_of_isSplit {A B B₁ B₂ : CycleSum}
    (hs : IsSplit A B B₁ B₂) :
    Finset.image₂ (· + ·) (solutions A B₁) (solutions A B₂) ⊆ solutions A B := by
  obtain ⟨hinst₁, _, hB⟩ := isSplit_iff.mp hs
  have hA : A ≠ 0 := (isInstance_iff.mp hinst₁).1
  intro X hX
  obtain ⟨X₁, hX₁, X₂, hX₂, rfl⟩ := Finset.mem_image₂.mp hX
  rw [mem_solutions_iff hA] at hX₁ hX₂ ⊢
  rw [left_distrib, hX₁, hX₂, ← hB]

/-- Solution-count multiplicativity for a perfect split with disjoint instance supports. -/
theorem solCount_eq_mul_of_isPerfectSplit_of_disjoint {A B B₁ B₂ : CycleSum}
    (hp : IsPerfectSplit A B B₁ B₂)
    (hdisj : Disjoint (instanceSupport A B₁) (instanceSupport A B₂)) :
    solCount A B = solCount A B₁ * solCount A B₂ := by
  obtain ⟨hs, heq⟩ := isPerfectSplit_iff.mp hp
  have hA : A ≠ 0 := (isInstance_iff.mp (isSplit_iff.mp hs).1).1
  rw [solCount_def, solCount_def, solCount_def, heq, Finset.card_image₂_iff]
  rintro ⟨X₁, X₂⟩ hX ⟨Y₁, Y₂⟩ hY hsum
  simp only [Set.mem_prod, Finset.mem_coe] at hX hY
  obtain ⟨rfl, rfl⟩ := eq_of_add_eq_add_of_support_subset_of_disjoint
    (support_subset_instanceSupport_of_mem_solutions hA hX.1)
    (support_subset_instanceSupport_of_mem_solutions hA hY.1)
    (support_subset_instanceSupport_of_mem_solutions hA hX.2)
    (support_subset_instanceSupport_of_mem_solutions hA hY.2) hsum hdisj
  rfl

private noncomputable def filterSupport (X : CycleSum) (S : Finset ℕ) : CycleSum :=
  ⟨X.toFinsupp.filter fun q : ℕ+ ↦ (q : ℕ) ∈ S⟩

private lemma coeff_filterSupport (X : CycleSum) (S : Finset ℕ) (l : ℕ) :
    (filterSupport X S).coeff l = if l ∈ S then X.coeff l else 0 := by
  by_cases hl : 0 < l
  · rw [coeff_def, filterSupport]; simp only [hl, ↓reduceDIte, Finsupp.filter_apply]
    change (if l ∈ S then X.toFinsupp (Nat.toPNat l hl) else 0) = _
    rw [← coeff_pnat]; rfl
  · simp [Nat.eq_zero_of_not_pos hl]

private lemma support_filterSupport (X : CycleSum) (S : Finset ℕ) :
    (filterSupport X S).support = X.support ∩ S := by
  ext l; simp only [mem_support_iff, coeff_filterSupport, Finset.mem_inter]
  split_ifs with h <;> simp [h]

private lemma filterSupport_add_filterSupport {X : CycleSum} {S₁ S₂ : Finset ℕ}
    (hsub : X.support ⊆ S₁ ∪ S₂) (hdisj : Disjoint S₁ S₂) :
    filterSupport X S₁ + filterSupport X S₂ = X := by
  apply ext_coeff_all; intro l
  rw [coeff_add, coeff_filterSupport, coeff_filterSupport]
  by_cases hl1 : l ∈ S₁
  · simp [hl1, Finset.disjoint_left.mp hdisj hl1]
  · by_cases hl2 : l ∈ S₂
    · simp [hl1, hl2]
    · simp [hl1, hl2, coeff_eq_zero_of_notMem_support fun h ↦
        (Finset.mem_union.mp (hsub h)).elim hl1 hl2]

/-- A split $(A, B_1), (A, B_2)$ of a consistent instance $(A, B)$ with disjoint supports
$L(B_1), L(B_2)$ whose instance supports partition $L(A, B)$ is a consistent perfect split. -/
theorem isConsistentSplit_and_isPerfectSplit_of_disjoint {A B B₁ B₂ : CycleSum}
    (hc : IsConsistent A B) (hs : IsSplit A B B₁ B₂)
    (hdisjB : Disjoint B₁.support B₂.support)
    (hdisjL : Disjoint (instanceSupport A B₁) (instanceSupport A B₂))
    (hunion : instanceSupport A B₁ ∪ instanceSupport A B₂ = instanceSupport A B) :
    IsConsistentSplit A B B₁ B₂ ∧ IsPerfectSplit A B B₁ B₂ := by
  obtain ⟨hinst₁, hinst₂, hB⟩ := isSplit_iff.mp hs
  obtain ⟨_, hconsB⟩ := isConsistent_iff.mp hc
  have hA : A ≠ 0 := (isInstance_iff.mp hinst₁).1
  have heq_lcm :
      lcmFinset A.support (instanceSupport A B₁) ∪ lcmFinset A.support (instanceSupport A B₂) =
        B₁.support ∪ B₂.support := by
    rw [← lcmFinset_union_right, hunion, hconsB, hB, support_add]
  obtain ⟨hlcm1, hlcm2⟩ := eq_of_union_eq_union_of_subset_of_disjoint
    (lcmFinset_support_instanceSupport_subset A B₁)
    (lcmFinset_support_instanceSupport_subset A B₂) heq_lcm hdisjB
  refine ⟨isConsistentSplit_iff.mpr ⟨hs, isConsistent_iff.mpr ⟨hinst₁, hlcm1⟩,
    isConsistent_iff.mpr ⟨hinst₂, hlcm2⟩⟩, isPerfectSplit_iff.mpr ⟨hs, ?_⟩⟩
  refine Finset.Subset.antisymm (fun X hX ↦ ?_) (image₂_add_solutions_subset_of_isSplit hs)
  let X₁ := filterSupport X (instanceSupport A B₁)
  let X₂ := filterSupport X (instanceSupport A B₂)
  have hXsum : X₁ + X₂ = X := filterSupport_add_filterSupport
    (hunion ▸ support_subset_instanceSupport_of_mem_solutions hA hX) hdisjL
  have hAX : A * X₁ + A * X₂ = B₁ + B₂ := by
    rw [← left_distrib, hXsum, (mem_solutions_iff hA).mp hX, hB]
  have hsupp1 : (A * X₁).support ⊆ B₁.support :=
    (support_mul A X₁ ▸ lcmFinset_mono Finset.Subset.rfl
      (support_filterSupport X _ ▸ Finset.inter_subset_right)).trans
      (lcmFinset_support_instanceSupport_subset A B₁)
  have hsupp2 : (A * X₂).support ⊆ B₂.support :=
    (support_mul A X₂ ▸ lcmFinset_mono Finset.Subset.rfl
      (support_filterSupport X _ ▸ Finset.inter_subset_right)).trans
      (lcmFinset_support_instanceSupport_subset A B₂)
  obtain ⟨hAX1, hAX2⟩ := eq_of_add_eq_add_of_support_subset_of_disjoint
    hsupp1 Finset.Subset.rfl hsupp2 Finset.Subset.rfl hAX hdisjB
  exact Finset.mem_image₂.mpr
    ⟨X₁, (mem_solutions_iff hA).mpr hAX1, X₂, (mem_solutions_iff hA).mpr hAX2, hXsum⟩

/-- Sum of cycles obtained by retaining all cycles of `B` whose length `l` has
`padicValNat p l = v`. -/
noncomputable def filterByPadicVal (B : CycleSum) (p v : ℕ) : CycleSum :=
  ⟨B.toFinsupp.filter fun q : ℕ+ ↦ padicValNat p (q : ℕ) = v⟩

/-- Explicit definition of `filterByPadicVal B p v`. -/
theorem filterByPadicVal_def (B : CycleSum) (p v : ℕ) :
    filterByPadicVal B p v = ⟨B.toFinsupp.filter fun q : ℕ+ ↦ padicValNat p (q : ℕ) = v⟩ := rfl

/-- Multiplicity of `filterByPadicVal B p v`. -/
@[simp]
theorem coeff_filterByPadicVal (B : CycleSum) (p v l : ℕ) :
    (filterByPadicVal B p v).coeff l = if padicValNat p l = v then B.coeff l else 0 := by
  by_cases hl : 0 < l
  · rw [coeff_def, filterByPadicVal]; simp only [hl, ↓reduceDIte, Finsupp.filter_apply]
    change (if padicValNat p l = v then B.toFinsupp (Nat.toPNat l hl) else 0) = _
    rw [← coeff_pnat]; rfl
  · simp [Nat.eq_zero_of_not_pos hl]

/-- `filterByPadicVal B p v` is a subgraph of `B`. -/
theorem filterByPadicVal_le (B : CycleSum) (p v : ℕ) : filterByPadicVal B p v ≤ B := by
  rw [le_iff_coeff]; intro l; rw [coeff_filterByPadicVal]; split_ifs <;> simp

/-- Support of `filterByPadicVal B p v`. -/
theorem support_filterByPadicVal (B : CycleSum) (p v : ℕ) :
    (filterByPadicVal B p v).support = B.support.filter fun l ↦ padicValNat p l = v := by
  ext l; simp only [mem_support_iff, coeff_filterByPadicVal, Finset.mem_filter]
  split_ifs with h <;> simp [h]

/-- `filterByPadicVal B p v` and `B - filterByPadicVal B p v` have disjoint supports. -/
theorem disjoint_support_filterByPadicVal_tsub (B : CycleSum) (p v : ℕ) :
    Disjoint (filterByPadicVal B p v).support (B - filterByPadicVal B p v).support := by
  rw [Finset.disjoint_left]; intro l h1 h2
  rw [mem_support_iff, coeff_filterByPadicVal] at h1
  rw [mem_support_iff, coeff_tsub, coeff_filterByPadicVal] at h2
  split_ifs at h1 h2 <;> omega

private lemma support_tsub_filterByPadicVal (B : CycleSum) (p v : ℕ) :
    (B - filterByPadicVal B p v).support = B.support.filter fun l ↦ padicValNat p l ≠ v := by
  ext l; simp only [mem_support_iff, coeff_tsub, coeff_filterByPadicVal, Finset.mem_filter]
  split_ifs with h <;> simp [h]

private lemma filterByPadicVal_smul_cycle_add_eq_left {c₁ c₂ l₁ l₂ p v : ℕ}
    (h1 : padicValNat p l₁ = v) (h2 : padicValNat p l₂ ≠ v) :
    filterByPadicVal (c₁ • cycle l₁ + c₂ • cycle l₂) p v = c₁ • cycle l₁ := by
  have hne : l₁ ≠ l₂ := fun h ↦ h2 (h ▸ h1)
  apply ext_coeff; intro l _
  rw [coeff_filterByPadicVal, coeff_add, coeff_nsmul, coeff_nsmul]
  by_cases hl1 : l = l₁
  · subst hl1
    rw [coeff_cycle_ne hne, mul_zero, add_zero]
    simp only [h1, ↓reduceIte]
  · rw [coeff_cycle_ne hl1, mul_zero, zero_add]
    by_cases hl2 : l = l₂
    · subst hl2; simp only [h2, ↓reduceIte]
    · rw [coeff_cycle_ne hl2, mul_zero, ite_self]

/-- Non-basic witness: if $(A, B)$ is a non-basic instance, there exist $b \in L(B)$ and a prime
$p$ such that $\nu_p(a) < \nu_p(b)$ for all $a \in L(A)$. -/
theorem exists_witness_not_isBasic {A B : CycleSum} (hinst : IsInstance A B)
    (hnb : ¬ IsBasic A B) :
    ∃ b ∈ B.support, ∃ p : ℕ, p.Prime ∧ ∀ a ∈ A.support, padicValNat p a < padicValNat p b := by
  rw [isBasic_iff_padicValNat] at hnb; push Not at hnb
  obtain ⟨p, hp, b, hb, hlt⟩ := hnb hinst
  exact ⟨b, hb, p, hp, hlt⟩

private lemma instanceSupport_subset_of_le {A B' B : CycleSum} (h : B' ≤ B) :
    instanceSupport A B' ⊆ instanceSupport A B := by
  have hsz : B'.size ≤ B.size := by
    have hadd := size.map_add B' (B - B')
    rw [add_tsub_cancel_of_le h] at hadd; omega
  have hsupp : B'.support ⊆ B.support := fun l hl ↦
    mem_support_iff.mpr (lt_of_lt_of_le (mem_support_iff.mp hl) (le_iff_coeff.mp h l))
  intro x hx; rw [mem_instanceSupport] at hx ⊢
  exact ⟨hx.1, hx.2.1.trans (Nat.div_le_div_right hsz), hx.2.2.trans hsupp⟩

private lemma padicValNat_lcm_eq_of_lt {p a x v : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hx : x ≠ 0)
    (hlt : padicValNat p a < v) (hxv : padicValNat p x = v) :
    padicValNat p (Nat.lcm a x) = v := by
  rw [padicValNat_lcm hp ha hx, hxv]; exact max_eq_right (le_of_lt hlt)

private lemma padicValNat_lcm_ne_of_lt {p a x v : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hx : x ≠ 0)
    (hlt : padicValNat p a < v) (hxv : padicValNat p x ≠ v) :
    padicValNat p (Nat.lcm a x) ≠ v := by
  rw [padicValNat_lcm hp ha hx]; intro hmax
  rcases max_choice (padicValNat p a) (padicValNat p x) with hm | hm
  · rw [hm] at hmax; omega
  · exact hxv (hm ▸ hmax)

/-- For a consistent compact instance $(A, B)$ and witness $b \in L(B)$ with prime $p$ satisfying
$\nu_p(a) < \nu_p(b)$ for all $a \in L(A)$, splitting $B$ at $\nu_p(b)$ yields a perfect split
with disjoint supports, disjoint instance supports, $L(A, B_1) \cup L(A, B_2) \subseteq L(A, B)$,
and $p \mid L(A, B_1)$. -/
theorem splitByPadicVal_spec {A B : CycleSum} {b p : ℕ}
    (hc : IsConsistent A B) (hcomp : IsCompact A B)
    (hb : b ∈ B.support) (hp : p.Prime) (hlt : ∀ a ∈ A.support, padicValNat p a < padicValNat p b) :
    IsSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      IsPerfectSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      Disjoint (filterByPadicVal B p (padicValNat p b)).support
        (B - filterByPadicVal B p (padicValNat p b)).support ∧
      Disjoint (instanceSupport A (filterByPadicVal B p (padicValNat p b)))
        (instanceSupport A (B - filterByPadicVal B p (padicValNat p b))) ∧
      instanceSupport A (filterByPadicVal B p (padicValNat p b)) ∪
        instanceSupport A (B - filterByPadicVal B p (padicValNat p b)) ⊆ instanceSupport A B ∧
      DvdAll p (instanceSupport A (filterByPadicVal B p (padicValNat p b))) := by
  let B₁ := filterByPadicVal B p (padicValNat p b)
  let B₂ := B - B₁
  change IsSplit A B B₁ B₂ ∧ IsPerfectSplit A B B₁ B₂ ∧ Disjoint B₁.support B₂.support ∧
    Disjoint (instanceSupport A B₁) (instanceSupport A B₂) ∧
    instanceSupport A B₁ ∪ instanceSupport A B₂ ⊆ instanceSupport A B ∧
    DvdAll p (instanceSupport A B₁)
  have hA : A ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).1
  obtain ⟨a₀, ha₀⟩ := nonempty_support_of_ne_zero hA
  have hvpos : 1 ≤ padicValNat p b := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt a₀ ha₀)
  have hB1_le : B₁ ≤ B := filterByPadicVal_le B p (padicValNat p b)
  have hB2_le : B₂ ≤ B := le_iff_coeff.mpr fun l ↦ by rw [coeff_tsub]; exact Nat.sub_le _ _
  have hBsum : B = B₁ + B₂ := (add_tsub_cancel_of_le hB1_le).symm
  have hB1 : B₁ ≠ 0 := by
    refine mt support_eq_empty_iff.mpr (Finset.ne_empty_of_mem (a := b) ?_)
    rw [support_filterByPadicVal, Finset.mem_filter]; exact ⟨hb, rfl⟩
  have hB2 : B₂ ≠ 0 := by
    intro hB2_zero
    have hsupp2 : B₂.support = ∅ := by rw [hB2_zero, support_zero]
    have hval_all : ∀ l ∈ B.support, padicValNat p l = padicValNat p b := by
      intro l hl; by_contra hne
      have hl2 : l ∈ B₂.support := by
        rw [support_tsub_filterByPadicVal, Finset.mem_filter]; exact ⟨hl, hne⟩
      exact Finset.notMem_empty _ (hsupp2 ▸ hl2)
    have hdvd_gcd : p ∣ finsetGcd (instanceSupport A B) := by
      rw [dvd_finsetGcd_iff]; intro x hx
      have hlcmB := lcmFinset_singleton_subset_of_mem_instanceSupport hx
        (mem_lcmFinset.mpr ⟨a₀, ha₀, x, Finset.mem_singleton_self x, rfl⟩)
      have hval_lcm := hval_all _ hlcmB
      rw [padicValNat_lcm hp (pos_of_mem_support ha₀).ne'
        (pos_of_mem_instanceSupport hx).ne'] at hval_lcm
      have hlt0 := hlt a₀ ha₀
      have hx_eq : padicValNat p x = padicValNat p b := by
        rcases max_choice (padicValNat p a₀) (padicValNat p x) with hm | hm <;> omega
      exact dvd_of_one_le_padicValNat hp (hx_eq ▸ hvpos)
    rw [(isCompact_iff.mp hcomp).2] at hdvd_gcd
    exact hp.ne_one (Nat.dvd_one.mp hdvd_gcd)
  have hs : IsSplit A B B₁ B₂ := isSplit_iff.mpr
    ⟨isInstance_iff.mpr ⟨hA, hB1⟩, isInstance_iff.mpr ⟨hA, hB2⟩, hBsum⟩
  have hdisjB := disjoint_support_filterByPadicVal_tsub B p (padicValNat p b)
  have hdisjL : Disjoint (instanceSupport A B₁) (instanceSupport A B₂) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisjB
      (lcmFinset_singleton_subset_of_mem_instanceSupport hx1
        (mem_lcmFinset.mpr ⟨a₀, ha₀, x, Finset.mem_singleton_self x, rfl⟩))
      (lcmFinset_singleton_subset_of_mem_instanceSupport hx2
        (mem_lcmFinset.mpr ⟨a₀, ha₀, x, Finset.mem_singleton_self x, rfl⟩))
  have hunion_sub : instanceSupport A B₁ ∪ instanceSupport A B₂ ⊆ instanceSupport A B :=
    Finset.union_subset (instanceSupport_subset_of_le hB1_le) (instanceSupport_subset_of_le hB2_le)
  have hdvdAll : DvdAll p (instanceSupport A B₁) := by
    rw [dvdAll_iff]; intro x hx
    have hm1 := lcmFinset_singleton_subset_of_mem_instanceSupport hx
      (mem_lcmFinset.mpr ⟨a₀, ha₀, x, Finset.mem_singleton_self x, rfl⟩)
    rw [support_filterByPadicVal, Finset.mem_filter] at hm1
    have hval := hm1.2
    rw [padicValNat_lcm hp (pos_of_mem_support ha₀).ne'
      (pos_of_mem_instanceSupport hx).ne'] at hval
    have hlt0 := hlt a₀ ha₀
    have hx_eq : padicValNat p x = padicValNat p b := by
      rcases max_choice (padicValNat p a₀) (padicValNat p x) with hm | hm <;> omega
    exact dvd_of_one_le_padicValNat hp (hx_eq ▸ hvpos)
  refine ⟨hs, isPerfectSplit_iff.mpr ⟨hs, ?_⟩, hdisjB, hdisjL, hunion_sub, hdvdAll⟩
  refine Finset.Subset.antisymm (fun X hX ↦ ?_) (image₂_add_solutions_subset_of_isSplit hs)
  let X₁ := filterByPadicVal X p (padicValNat p b)
  let X₂ := X - X₁
  have hXsum : X₁ + X₂ = X := add_tsub_cancel_of_le (filterByPadicVal_le X p (padicValNat p b))
  have hAX_eq : A * X = B := (mem_solutions_iff hA).mp hX
  have hAX : A * X₁ + A * X₂ = B₁ + B₂ := by
    rw [← left_distrib, hXsum, hAX_eq, ← hBsum]
  have hsupp1 : (A * X₁).support ⊆ B₁.support := by
    intro l hl
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_lcmFinset.mp (support_mul A X₁ ▸ hl)
    rw [support_filterByPadicVal, Finset.mem_filter] at hx ⊢
    exact ⟨hAX_eq ▸ support_mul A X ▸ mem_lcmFinset.mpr ⟨a, ha, x, hx.1, rfl⟩,
      padicValNat_lcm_eq_of_lt hp (pos_of_mem_support ha).ne'
        (pos_of_mem_support hx.1).ne' (hlt a ha) hx.2⟩
  have hsupp2 : (A * X₂).support ⊆ B₂.support := by
    intro l hl
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_lcmFinset.mp (support_mul A X₂ ▸ hl)
    rw [support_tsub_filterByPadicVal, Finset.mem_filter] at hx ⊢
    exact ⟨hAX_eq ▸ support_mul A X ▸ mem_lcmFinset.mpr ⟨a, ha, x, hx.1, rfl⟩,
      padicValNat_lcm_ne_of_lt hp (pos_of_mem_support ha).ne'
        (pos_of_mem_support hx.1).ne' (hlt a ha) hx.2⟩
  obtain ⟨hAX1, hAX2⟩ := eq_of_add_eq_add_of_support_subset_of_disjoint
    hsupp1 Finset.Subset.rfl hsupp2 Finset.Subset.rfl hAX hdisjB
  exact Finset.mem_image₂.mpr
    ⟨X₁, (mem_solutions_iff hA).mpr hAX1, X₂, (mem_solutions_iff hA).mpr hAX2, hXsum⟩

/-- Counterexample showing `IsConsistentSplit` and `L(A, B₁) ∪ L(A, B₂) = L(A, B)` fail in
general for `filterByPadicVal` splits: $(C_6, 2C_6 + C_{12})$ with `b = 12`, `p = 2` gives
`B₁ = C_{12}` with `instanceSupport (cycle 6) (cycle 12) = ∅`. -/
theorem not_isConsistentSplit_splitByPadicVal_example :
    let A := cycle 6
    let B := 2 • cycle 6 + cycle 12
    let B₁ := filterByPadicVal B 2 (padicValNat 2 12)
    let B₂ := B - B₁
    IsConsistent A B ∧ ¬ IsBasic A B ∧ IsCompact A B ∧
      12 ∈ B.support ∧ Nat.Prime 2 ∧
      (∀ a ∈ A.support, padicValNat 2 a < padicValNat 2 12) ∧
      ¬ IsConsistentSplit A B B₁ B₂ ∧
      instanceSupport A B₁ ∪ instanceSupport A B₂ ≠ instanceSupport A B := by
  dsimp only
  have hv12 : padicValNat 2 12 = 2 :=
    padicValNat_eq_of_eq_pow_mul 2 3 Nat.prime_two (by decide) (by decide) rfl
  have hv6 : padicValNat 2 6 = 1 :=
    padicValNat_eq_of_eq_pow_mul 1 3 Nat.prime_two (by decide) (by decide) rfl
  have hsuppA : (cycle 6).support = {6} := support_cycle_pos (by decide)
  have hsuppB : (2 • cycle 6 + cycle 12).support = {6, 12} := by
    rw [support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; rfl
  have hL : instanceSupport (cycle 6) (2 • cycle 6 + cycle 12) = {1, 2, 3, 4} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 4
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; rfl) {6, 12} hsuppB]
    decide
  have hB1_eq : filterByPadicVal (2 • cycle 6 + cycle 12) 2 (padicValNat 2 12) = cycle 12 := by
    rw [add_comm, ← one_smul ℕ (cycle 12)]
    exact filterByPadicVal_smul_cycle_add_eq_left rfl (by omega)
  have hB2_eq : (2 • cycle 6 + cycle 12) - cycle 12 = 2 • cycle 6 := by
    apply ext_coeff_all; intro l; rw [coeff_tsub, coeff_add, Nat.add_sub_cancel]
  have hL1 : instanceSupport (cycle 6) (cycle 12) = ∅ := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 2 (by simp [size_cycle]) {12}
      (support_cycle_pos (by decide))]
    decide
  have hL2 : instanceSupport (cycle 6) (2 • cycle 6) = {1, 2} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 2
      (by simp only [size_nsmul_eq, size_cycle]) {6}
      (by rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)])]
    decide
  have hcons : IsConsistent (cycle 6) (2 • cycle 6 + cycle 12) := by
    rw [isConsistent_iff, hL, hsuppA, hsuppB]
    exact ⟨isInstance_of_size_pos (by simp [size_cycle])
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; decide), by decide⟩
  have hnb : ¬ IsBasic (cycle 6) (2 • cycle 6 + cycle 12) := fun hb ↦
    absurd (hsuppA ▸ (isBasic_iff.mp hb).2 12 (hsuppB ▸ by decide)) (by decide)
  have hcomp : IsCompact (cycle 6) (2 • cycle 6 + cycle 12) :=
    isCompact_iff.mpr ⟨(isConsistent_iff.mp hcons).1, by rw [hL]; decide⟩
  have hlt : ∀ a ∈ (cycle 6).support, padicValNat 2 a < padicValNat 2 12 := by
    intro a ha; rw [hsuppA, Finset.mem_singleton] at ha; subst ha; omega
  have hb12_c : (12 : ℕ) ∈ (cycle 12).support := by
    rw [support_cycle_pos (by decide)]; exact Finset.mem_singleton_self 12
  refine ⟨hcons, hnb, hcomp, hsuppB ▸ by decide, Nat.prime_two, hlt, ?_, ?_⟩
  · intro hcs
    exact not_isConsistent_of_instanceSupport_eq_empty hb12_c hL1
      (hB1_eq ▸ (isConsistentSplit_iff.mp hcs).2.1)
  · rw [hB1_eq, hB2_eq, hL1, hL2, hL]; decide

/-- Counterexample showing that for the consistent non-basic compact instance
$(C_6, 4 C_{12} + C_{18})$, no choice of $(b, p)$ yields a consistent split via
`filterByPadicVal`. -/
theorem not_exists_consistentSplit_splitByPadicVal :
    let A := cycle 6
    let B := 4 • cycle 12 + cycle 18
    IsConsistent A B ∧ ¬ IsBasic A B ∧ IsCompact A B ∧
      ∀ b ∈ B.support, ∀ p : ℕ, p.Prime →
        (∀ a ∈ A.support, padicValNat p a < padicValNat p b) →
        ¬ IsConsistentSplit A B (filterByPadicVal B p (padicValNat p b))
          (B - filterByPadicVal B p (padicValNat p b)) := by
  dsimp only
  have hv2_12 : padicValNat 2 12 = 2 :=
    padicValNat_eq_of_eq_pow_mul 2 3 Nat.prime_two (by decide) (by decide) rfl
  have hv2_18 : padicValNat 2 18 = 1 :=
    padicValNat_eq_of_eq_pow_mul 1 9 Nat.prime_two (by decide) (by decide) rfl
  have hv3_12 : padicValNat 3 12 = 1 :=
    padicValNat_eq_of_eq_pow_mul 1 4 Nat.prime_three (by decide) (by decide) rfl
  have hv3_18 : padicValNat 3 18 = 2 :=
    padicValNat_eq_of_eq_pow_mul 2 2 Nat.prime_three (by decide) (by decide) rfl
  have hv3_6 : padicValNat 3 6 = 1 :=
    padicValNat_eq_of_eq_pow_mul 1 2 Nat.prime_three (by decide) (by decide) rfl
  have hv2_6 : padicValNat 2 6 = 1 :=
    padicValNat_eq_of_eq_pow_mul 1 3 Nat.prime_two (by decide) (by decide) rfl
  have hsuppA : (cycle 6).support = {6} := support_cycle_pos (by decide)
  have hsuppB : (4 • cycle 12 + cycle 18).support = {12, 18} := by
    rw [support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; rfl
  have hL : instanceSupport (cycle 6) (4 • cycle 12 + cycle 18) = {4, 9} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 11
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; rfl) {12, 18} hsuppB]
    decide
  have hcons : IsConsistent (cycle 6) (4 • cycle 12 + cycle 18) := by
    rw [isConsistent_iff, hL, hsuppA, hsuppB]
    exact ⟨isInstance_of_size_pos (by simp [size_cycle])
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; decide), by decide⟩
  have hnb : ¬ IsBasic (cycle 6) (4 • cycle 12 + cycle 18) := fun hb ↦
    absurd (hsuppA ▸ (isBasic_iff.mp hb).2 12 (hsuppB ▸ by decide)) (by decide)
  have hcomp : IsCompact (cycle 6) (4 • cycle 12 + cycle 18) :=
    isCompact_iff.mpr ⟨(isConsistent_iff.mp hcons).1, by rw [hL]; decide⟩
  have hL18 : instanceSupport (cycle 6) (cycle 18) = ∅ := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 3 (by simp [size_cycle]) {18}
      (support_cycle_pos (by decide))]
    decide
  have hb18_c : (18 : ℕ) ∈ (cycle 18).support := by
    rw [support_cycle_pos (by decide)]; exact Finset.mem_singleton_self 18
  have hnot18 : ¬ IsConsistent (cycle 6) (cycle 18) :=
    not_isConsistent_of_instanceSupport_eq_empty hb18_c hL18
  refine ⟨hcons, hnb, hcomp, fun b hb p hp hlt hcs ↦ ?_⟩
  have hlt6 := hlt 6 (hsuppA ▸ Finset.mem_singleton_self 6)
  have hpdvd : p ∣ b := dvd_of_one_le_padicValNat hp (by omega)
  rw [hsuppB, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · have hp_cases : p = 2 ∨ p = 3 := by
      have h12 : 12 = 2 * 2 * 3 := rfl
      rw [h12] at hpdvd
      rcases hp.dvd_mul.mp hpdvd with h22 | h3
      · rcases hp.dvd_mul.mp h22 with h2 | h2 <;>
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    rcases hp_cases with rfl | rfl
    · have hB1 : filterByPadicVal (4 • cycle 12 + cycle 18) 2 (padicValNat 2 12) =
          4 • cycle 12 := by
        conv_lhs => arg 1; arg 2; rw [← one_smul ℕ (cycle 18)]
        exact filterByPadicVal_smul_cycle_add_eq_left rfl (by omega)
      have hB2 : (4 • cycle 12 + cycle 18) - 4 • cycle 12 = cycle 18 := by
        apply ext_coeff_all; intro l; rw [coeff_tsub, coeff_add, Nat.add_sub_cancel_left]
      rw [hB1, hB2] at hcs
      exact hnot18 (isConsistentSplit_iff.mp hcs).2.2
    · omega
  · have hp_cases : p = 2 ∨ p = 3 := by
      have h18 : 18 = 2 * 3 * 3 := rfl
      rw [h18] at hpdvd
      rcases hp.dvd_mul.mp hpdvd with h23 | h3
      · rcases hp.dvd_mul.mp h23 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
    rcases hp_cases with rfl | rfl
    · omega
    · have hB1 : filterByPadicVal (4 • cycle 12 + cycle 18) 3 (padicValNat 3 18) =
          cycle 18 := by
        rw [add_comm, ← one_smul ℕ (cycle 18)]
        exact filterByPadicVal_smul_cycle_add_eq_left rfl (by omega)
      rw [hB1] at hcs
      exact hnot18 (isConsistentSplit_iff.mp hcs).2.1

/-- Under the divisibility hypothesis $A \mid B$, splitting a consistent compact instance $(A, B)$
at $\nu_p(b)$ gives a consistent perfect split. -/
theorem splitByPadicVal_consistent_spec {A B : CycleSum} {b p : ℕ}
    (hc : IsConsistent A B) (hcomp : IsCompact A B) (hdvd : A ∣ B)
    (hb : b ∈ B.support) (hp : p.Prime) (hlt : ∀ a ∈ A.support, padicValNat p a < padicValNat p b) :
    IsConsistentSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      IsPerfectSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      Disjoint (filterByPadicVal B p (padicValNat p b)).support
        (B - filterByPadicVal B p (padicValNat p b)).support ∧
      Disjoint (instanceSupport A (filterByPadicVal B p (padicValNat p b)))
        (instanceSupport A (B - filterByPadicVal B p (padicValNat p b))) ∧
      instanceSupport A (filterByPadicVal B p (padicValNat p b)) ∪
        instanceSupport A (B - filterByPadicVal B p (padicValNat p b)) ⊆ instanceSupport A B ∧
      DvdAll p (instanceSupport A (filterByPadicVal B p (padicValNat p b))) := by
  let B₁ := filterByPadicVal B p (padicValNat p b)
  let B₂ := B - B₁
  obtain ⟨hs, hperf, hdisjB, hdisjL, hunion_sub, hdvdAll⟩ :=
    splitByPadicVal_spec hc hcomp hb hp hlt
  have hinst₁ := (isSplit_iff.mp hs).1
  have hinst₂ := (isSplit_iff.mp hs).2.1
  have hA : A ≠ 0 := (isInstance_iff.mp hinst₁).1
  obtain ⟨X, hX⟩ := (dvd_iff_solutions_nonempty hA).mp hdvd
  rw [(isPerfectSplit_iff.mp hperf).2] at hX
  obtain ⟨X₁, hX₁, X₂, hX₂, _⟩ := Finset.mem_image₂.mp hX
  exact ⟨isConsistentSplit_iff.mpr ⟨hs,
    isConsistent_of_dvd hinst₁ ((dvd_iff_solutions_nonempty hA).mpr ⟨X₁, hX₁⟩),
    isConsistent_of_dvd hinst₂ ((dvd_iff_solutions_nonempty hA).mpr ⟨X₂, hX₂⟩)⟩,
    hperf, hdisjB, hdisjL, hunion_sub, hdvdAll⟩

/-- When every $x \in L(A, B)$ satisfies the split instance-size bound `x ≤ |B_i| / |A|`,
splitting a consistent compact instance $(A, B)$ at $\nu_p(b)$ gives a consistent perfect split
whose instance supports partition $L(A, B)$. -/
theorem splitByPadicVal_union_spec {A B : CycleSum} {b p : ℕ}
    (hc : IsConsistent A B) (hcomp : IsCompact A B)
    (hb : b ∈ B.support) (hp : p.Prime) (hlt : ∀ a ∈ A.support, padicValNat p a < padicValNat p b)
    (hsize : ∀ x ∈ instanceSupport A B,
      (padicValNat p x = padicValNat p b →
        x ≤ (filterByPadicVal B p (padicValNat p b)).size / A.size) ∧
      (padicValNat p x ≠ padicValNat p b →
        x ≤ (B - filterByPadicVal B p (padicValNat p b)).size / A.size)) :
    IsConsistentSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      IsPerfectSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      Disjoint (filterByPadicVal B p (padicValNat p b)).support
        (B - filterByPadicVal B p (padicValNat p b)).support ∧
      Disjoint (instanceSupport A (filterByPadicVal B p (padicValNat p b)))
        (instanceSupport A (B - filterByPadicVal B p (padicValNat p b))) ∧
      instanceSupport A (filterByPadicVal B p (padicValNat p b)) ∪
        instanceSupport A (B - filterByPadicVal B p (padicValNat p b)) = instanceSupport A B ∧
      DvdAll p (instanceSupport A (filterByPadicVal B p (padicValNat p b))) := by
  let B₁ := filterByPadicVal B p (padicValNat p b)
  let B₂ := B - B₁
  obtain ⟨hs, _, hdisjB, hdisjL, hunion_sub, hdvdAll⟩ :=
    splitByPadicVal_spec hc hcomp hb hp hlt
  have hunion : instanceSupport A B₁ ∪ instanceSupport A B₂ = instanceSupport A B := by
    refine Finset.Subset.antisymm hunion_sub fun x hx ↦ ?_
    have hx0 : x ≠ 0 := (pos_of_mem_instanceSupport hx).ne'
    have hxpos : 1 ≤ x := pos_of_mem_instanceSupport hx
    have hLcmB := lcmFinset_singleton_subset_of_mem_instanceSupport hx
    by_cases hv : padicValNat p x = padicValNat p b
    · refine Finset.mem_union_left _ (mem_instanceSupport.mpr ⟨hxpos, (hsize x hx).1 hv, ?_⟩)
      intro l hl; obtain ⟨a, ha, y, hy, rfl⟩ := mem_lcmFinset.mp hl
      rw [Finset.mem_singleton.mp hy, support_filterByPadicVal, Finset.mem_filter]
      exact ⟨hLcmB (mem_lcmFinset.mpr ⟨a, ha, x, Finset.mem_singleton_self x, rfl⟩),
        padicValNat_lcm_eq_of_lt hp (pos_of_mem_support ha).ne' hx0 (hlt a ha) hv⟩
    · refine Finset.mem_union_right _ (mem_instanceSupport.mpr ⟨hxpos, (hsize x hx).2 hv, ?_⟩)
      intro l hl; obtain ⟨a, ha, y, hy, rfl⟩ := mem_lcmFinset.mp hl
      rw [Finset.mem_singleton.mp hy, support_tsub_filterByPadicVal, Finset.mem_filter]
      exact ⟨hLcmB (mem_lcmFinset.mpr ⟨a, ha, x, Finset.mem_singleton_self x, rfl⟩),
        padicValNat_lcm_ne_of_lt hp (pos_of_mem_support ha).ne' hx0 (hlt a ha) hv⟩
  obtain ⟨hconsSplit, hperf⟩ :=
    isConsistentSplit_and_isPerfectSplit_of_disjoint hc hs hdisjB hdisjL hunion
  exact ⟨hconsSplit, hperf, hdisjB, hdisjL, hunion, hdvdAll⟩

/-- Every non-basic compact consistent instance admits a `filterByPadicVal` witness yielding a
perfect split with disjoint supports and $p \mid L(A, B_1)$. -/
theorem exists_perfect_split_of_not_isBasic_of_isCompact {A B : CycleSum}
    (hc : IsConsistent A B) (hnb : ¬ IsBasic A B) (hcomp : IsCompact A B) :
    ∃ b ∈ B.support, ∃ p : ℕ, p.Prime ∧
      (∀ a ∈ A.support, padicValNat p a < padicValNat p b) ∧
      IsSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      IsPerfectSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      Disjoint (filterByPadicVal B p (padicValNat p b)).support
        (B - filterByPadicVal B p (padicValNat p b)).support ∧
      Disjoint (instanceSupport A (filterByPadicVal B p (padicValNat p b)))
        (instanceSupport A (B - filterByPadicVal B p (padicValNat p b))) ∧
      instanceSupport A (filterByPadicVal B p (padicValNat p b)) ∪
        instanceSupport A (B - filterByPadicVal B p (padicValNat p b)) ⊆ instanceSupport A B ∧
      DvdAll p (instanceSupport A (filterByPadicVal B p (padicValNat p b))) := by
  obtain ⟨b, hb, p, hp, hlt⟩ := exists_witness_not_isBasic (isConsistent_iff.mp hc).1 hnb
  exact ⟨b, hb, p, hp, hlt, splitByPadicVal_spec hc hcomp hb hp hlt⟩

/-- When $A \mid B$, every non-basic compact consistent instance admits a `filterByPadicVal`
witness yielding a consistent perfect split with disjoint supports and $p \mid L(A, B_1)$. -/
theorem exists_consistent_perfect_split_of_not_isBasic_of_isCompact {A B : CycleSum}
    (hc : IsConsistent A B) (hnb : ¬ IsBasic A B) (hcomp : IsCompact A B) (hdvd : A ∣ B) :
    ∃ b ∈ B.support, ∃ p : ℕ, p.Prime ∧
      (∀ a ∈ A.support, padicValNat p a < padicValNat p b) ∧
      IsConsistentSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      IsPerfectSplit A B (filterByPadicVal B p (padicValNat p b))
        (B - filterByPadicVal B p (padicValNat p b)) ∧
      Disjoint (filterByPadicVal B p (padicValNat p b)).support
        (B - filterByPadicVal B p (padicValNat p b)).support ∧
      Disjoint (instanceSupport A (filterByPadicVal B p (padicValNat p b)))
        (instanceSupport A (B - filterByPadicVal B p (padicValNat p b))) ∧
      instanceSupport A (filterByPadicVal B p (padicValNat p b)) ∪
        instanceSupport A (B - filterByPadicVal B p (padicValNat p b)) ⊆ instanceSupport A B ∧
      DvdAll p (instanceSupport A (filterByPadicVal B p (padicValNat p b))) := by
  obtain ⟨b, hb, p, hp, hlt⟩ := exists_witness_not_isBasic (isConsistent_iff.mp hc).1 hnb
  exact ⟨b, hb, p, hp, hlt, splitByPadicVal_consistent_spec hc hcomp hdvd hb hp hlt⟩

/-- Explicit split of `B = 3 C_6 + 8 C_{12}` over `A = C_6` into `B₁ = 8 C_{12}` and
`B₂ = 3 C_6`, showing `solutions A B₁ = {4 C_4, C_4 + C_{12}}`,
`solutions A B₂ = {3 C_1, C_1 + C_2, C_3}`, and `solCount A B = 6`. -/
theorem split_example_spec :
    let A := cycle 6
    let B := 3 • cycle 6 + 8 • cycle 12
    let B₁ := 8 • cycle 12
    let B₂ := 3 • cycle 6
    IsConsistentSplit A B B₁ B₂ ∧ IsPerfectSplit A B B₁ B₂ ∧
      solutions A B₁ = {4 • cycle 4, cycle 4 + cycle 12} ∧
      solutions A B₂ = {3 • cycle 1, cycle 1 + cycle 2, cycle 3} ∧
      solCount A B = 6 := by
  dsimp only
  have hA0 : cycle 6 ≠ 0 := cycle_ne_zero (by decide)
  have hv12 : padicValNat 2 12 = 2 :=
    padicValNat_eq_of_eq_pow_mul 2 3 Nat.prime_two (by decide) (by decide) rfl
  have hv6 : padicValNat 2 6 = 1 :=
    padicValNat_eq_of_eq_pow_mul 1 3 Nat.prime_two (by decide) (by decide) rfl
  have hL1 : instanceSupport (cycle 6) (8 • cycle 12) = {4, 12} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 16
      (by simp only [size_nsmul_eq, size_cycle]) {12}
      (by rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)])]
    decide
  have hL2 : instanceSupport (cycle 6) (3 • cycle 6) = {1, 2, 3} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 3
      (by simp only [size_nsmul_eq, size_cycle]) {6}
      (by rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)])]
    decide
  have hB1_eq : filterByPadicVal (3 • cycle 6 + 8 • cycle 12) 2 (padicValNat 2 12) =
      8 • cycle 12 := by
    rw [add_comm]
    exact filterByPadicVal_smul_cycle_add_eq_left rfl (by omega)
  have hB2_eq : (3 • cycle 6 + 8 • cycle 12) - 8 • cycle 12 = 3 • cycle 6 := by
    apply ext_coeff_all; intro l; rw [coeff_tsub, coeff_add, Nat.add_sub_cancel]
  have hmul6_4 : cycle 6 * cycle 4 = 2 • cycle 12 := by
    rw [cycle_mul_cycle (by decide) (by decide)]; rfl
  have hmul6_12 : cycle 6 * cycle 12 = 6 • cycle 12 := by
    rw [cycle_mul_cycle (by decide) (by decide)]; rfl
  have hmul6_1 : cycle 6 * cycle 1 = cycle 6 := by rw [← one_eq_cycle_one, mul_one]
  have hmul6_2 : cycle 6 * cycle 2 = 2 • cycle 6 := by
    rw [cycle_mul_cycle (by decide) (by decide)]; rfl
  have hmul6_3 : cycle 6 * cycle 3 = 3 • cycle 6 := by
    rw [cycle_mul_cycle (by decide) (by decide)]; rfl
  have hsol1 : solutions (cycle 6) (8 • cycle 12) = {4 • cycle 4, cycle 4 + cycle 12} := by
    ext X; rw [mem_solutions_iff hA0, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hX
      have hXmem : X ∈ solutions (cycle 6) (8 • cycle 12) := (mem_solutions_iff hA0).mpr hX
      have hXeq := eq_sum_coeff_smul_cycle
        (hL1 ▸ support_subset_instanceSupport_of_mem_solutions hA0 hXmem)
      rw [Finset.sum_pair (by decide)] at hXeq
      have hmul : cycle 6 * X = (2 * X.coeff 4 + 6 * X.coeff 12) • cycle 12 := by
        nth_rw 1 [hXeq]
        rw [left_distrib, mul_smul_comm, mul_smul_comm, hmul6_4, hmul6_12, smul_smul, smul_smul,
          Nat.mul_comm (X.coeff 4) 2, Nat.mul_comm (X.coeff 12) 6, ← add_smul]
      rw [hmul] at hX
      have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 12) hX
      rw [coeff_nsmul, coeff_nsmul, coeff_cycle_self (by decide), mul_one, mul_one] at hc
      have hcases : (X.coeff 4 = 4 ∧ X.coeff 12 = 0) ∨ (X.coeff 4 = 1 ∧ X.coeff 12 = 1) := by
        omega
      rcases hcases with ⟨h4, h12⟩ | ⟨h4, h12⟩
      · left; rw [hXeq, h4, h12, zero_smul, add_zero]
      · right; rw [hXeq, h4, h12, one_smul, one_smul]
    · rintro (rfl | rfl)
      · rw [mul_smul_comm, hmul6_4, smul_smul]; rfl
      · rw [left_distrib, hmul6_4, hmul6_12, ← add_smul]
  have hsol2 : solutions (cycle 6) (3 • cycle 6) = {3 • cycle 1, cycle 1 + cycle 2, cycle 3} := by
    ext X; rw [mem_solutions_iff hA0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hX
      have hXmem : X ∈ solutions (cycle 6) (3 • cycle 6) := (mem_solutions_iff hA0).mpr hX
      have hXeq := eq_sum_coeff_smul_cycle
        (hL2 ▸ support_subset_instanceSupport_of_mem_solutions hA0 hXmem)
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hXeq
      have hsz : X.size = X.coeff 1 + 2 * X.coeff 2 + 3 * X.coeff 3 := by
        nth_rw 1 [hXeq]
        simp only [size.map_add, size_nsmul_eq, size_cycle]
        omega
      have hsz3 : X.size = 3 := by
        have hs := (size_eq_div_of_mem_solutions hA0 hXmem).1
        rw [size_nsmul_eq, size_cycle] at hs; exact hs
      have hsum : X.coeff 1 + 2 * X.coeff 2 + 3 * X.coeff 3 = 3 := hsz.symm.trans hsz3
      have hcases : (X.coeff 1 = 3 ∧ X.coeff 2 = 0 ∧ X.coeff 3 = 0) ∨
          (X.coeff 1 = 1 ∧ X.coeff 2 = 1 ∧ X.coeff 3 = 0) ∨
          (X.coeff 1 = 0 ∧ X.coeff 2 = 0 ∧ X.coeff 3 = 1) := by omega
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; rw [hXeq, h1, h2, h3, zero_smul, zero_smul, add_zero, add_zero]
      · right; left; rw [hXeq, h1, h2, h3, one_smul, one_smul, zero_smul, add_zero]
      · right; right; rw [hXeq, h1, h2, h3, zero_smul, zero_smul, one_smul, zero_add, zero_add]
    · rintro (rfl | rfl | rfl)
      · rw [mul_smul_comm, hmul6_1]
      · rw [left_distrib, hmul6_1, hmul6_2]
        nth_rw 1 [← one_smul ℕ (cycle 6)]; rw [← add_smul]
      · exact hmul6_3
  have hcomp : IsCompact (cycle 6) (3 • cycle 6 + 8 • cycle 12) :=
    isCompact_iff.mpr ⟨(isConsistent_iff.mp isConsistent_example_two).1,
      by rw [instanceSupport_example_two]; decide⟩
  have hsuppB : (3 • cycle 6 + 8 • cycle 12).support = {6, 12} := by
    rw [support_add, support_nsmul_pos (by decide), support_nsmul_pos (by decide),
      support_cycle_pos (by decide), support_cycle_pos (by decide)]; rfl
  have hlt : ∀ a ∈ (cycle 6).support, padicValNat 2 a < padicValNat 2 12 := by
    intro a ha; rw [support_cycle_pos (by decide), Finset.mem_singleton] at ha; subst ha; omega
  have hdvd : cycle 6 ∣ 3 • cycle 6 + 8 • cycle 12 := by
    refine ⟨3 • cycle 1 + 4 • cycle 4, ?_⟩
    rw [left_distrib, mul_smul_comm, mul_smul_comm, hmul6_1, hmul6_4, smul_smul]; rfl
  have hsplit := splitByPadicVal_consistent_spec isConsistent_example_two hcomp hdvd
    (hsuppB ▸ by decide) Nat.prime_two hlt
  rw [hB1_eq, hB2_eq] at hsplit
  obtain ⟨hcs, hperf, _, hdisjL, _, _⟩ := hsplit
  have hcard1 : solCount (cycle 6) (8 • cycle 12) = 2 := by
    rw [solCount_def, hsol1, Finset.card_pair]; intro h
    have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 12) h
    simp only [coeff_nsmul, coeff_add, coeff_cycle] at hc
    exact absurd hc (by decide)
  have hcard2 : solCount (cycle 6) (3 • cycle 6) = 3 := by
    rw [solCount_def, hsol2, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 3) h
      simp only [coeff_add, coeff_cycle] at hc
      exact absurd hc (by decide)
    · intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 2) h1
        simp only [coeff_nsmul, coeff_add, coeff_cycle] at hc
        exact absurd hc (by decide)
      · rw [Finset.mem_singleton] at h2
        have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 3) h2
        simp only [coeff_nsmul, coeff_cycle] at hc
        exact absurd hc (by decide)
  have hcnt : solCount (cycle 6) (3 • cycle 6 + 8 • cycle 12) = 6 := by
    rw [solCount_eq_mul_of_isPerfectSplit_of_disjoint hperf hdisjL, hcard1, hcard2]
  exact ⟨hcs, hperf, hsol1, hsol2, hcnt⟩

/-- Instance support calculation showing `L(C_6, 3 C_6) = {1, 2, 3}` and `6 ∉ L(C_6, 3 C_6)`
since `6 > |3 C_6| / |C_6| = 3`. -/
theorem not_mem_instanceSupport_split_example_six :
    instanceSupport (cycle 6) (3 • cycle 6) = {1, 2, 3} ∧
      6 ∉ instanceSupport (cycle 6) (3 • cycle 6) := by
  have hL2 : instanceSupport (cycle 6) (3 • cycle 6) = {1, 2, 3} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 3
      (by simp only [size_nsmul_eq, size_cycle]) {6}
      (by rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)])]
    decide
  exact ⟨hL2, fun h ↦ absurd (hL2 ▸ h) (by decide)⟩

end CycleSum

end Papers.arxiv_2504_11943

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

public import Papers.arxiv_2504_11943.CycleOperations
public import Papers.arxiv_2504_11943.SupportTheory

import Mathlib.Tactic.Ring

/-!
# Instance Reduction, Decomposition Theory, Principal Support, and Distinct-Length Instances

Formalization of Section 4.2 instance reduction, Section 4.3 decomposition theory, Section 5
principal
support theory, and Section 6 bullet 3 from
`2026-01-07_div_R1.tex`.

## Main declarations

- **Section 4.2**: `CycleSum.reduceInstance`, `CycleSum.reduceInstance_def`,
  `CycleSum.reduceInstancePrime_spec`, `CycleSum.reduceInstance_spec`,
  `CycleSum.reduceInstance_example`.
- **Section 4.3**: `CycleSum.sumScaleSolutions`, `CycleSum.sumScaleSolutions_nil`,
  `CycleSum.sumScaleSolutions_cons`, `CycleSum.sumScaleSolutions_singleton`,
  `CycleSum.sumScaleSolutions_append`, `CycleSum.IsDecomposition`, `CycleSum.IsBasicDecomposition`,
  `CycleSum.IsDisjointDecomposition`, `CycleSum.solCount_eq_prod_of_isDisjointDecomposition`,
  `CycleSum.counterexample_solCount_ne_prod_of_isBasicDecomposition`,
  `CycleSum.not_exists_consistentSplit_four_cycle_twelve_add_eighteen`,
  `CycleSum.decomposition_step_or_empty`, `CycleSum.decomposition_succ_of_not_isBasic_of_dvd`,
  `CycleSum.exists_basic_disjointDecomposition_of_dvd`, `CycleSum.exists_lemma2_basic_list`,
  `CycleSum.decomposition_example`.
- **Section 5**: `CycleSum.principalSupport`, `CycleSum.principalSupport_def`,
  `CycleSum.mem_principalSupport`, `CycleSum.exists_min_cycle_le_of_mul_eq`,
  `CycleSum.unique_extension_of_support_subset`,
  `CycleSum.unique_extension_of_support_subset_principalSupport`,
  `CycleSum.eq_of_eq_on_principalSupport_of_mem_solutions`,
  `CycleSum.principalSupport_eq_filter_not_mem_multiplesSet`,
  `CycleSum.principalSupport_subset_one_of_isBasic_prime_support`,
  `CycleSum.principalSupport_eq_empty_of_isConsistent_of_one_mem`,
  `CycleSum.solCount_le_one_of_isConsistent_of_one_mem`,
  `CycleSum.not_solCount_eq_one_of_isConsistent_of_one_mem`.
- **Section 6**: `CycleSum.filterByPadicVal_coeff_le_one`, `CycleSum.cycleDiv_coeff_le_one`,
  `CycleSum.solutions_subset_one_of_isBasic_of_coeff_le_one`,
  `CycleSum.solCount_le_one_of_coeff_le_one`.

## Source correspondence

- **Section 4.2** (`lines 838-884`, `945-985`): `reduceInstance`, `\label{lem:instance-reduction}`
  (`reduceInstancePrime_spec`), `\label{lem:instance-full-reduction}` (`reduceInstance_spec`),
  `\label{ex:reduction}` (`reduceInstance_example`).
- **Section 4.3** (`lines 630-669`, `993-1043`): `sumScaleSolutions`, `IsDecomposition`,
  `IsBasicDecomposition`, `IsDisjointDecomposition`, `\label{lem:decomposition}`
  (`decomposition_succ_of_not_isBasic_of_dvd`, `decomposition_step_or_empty`),
  `\label{lem:decompo2}` (`exists_basic_disjointDecomposition_of_dvd`), `\label{lem:main}`
  (`exists_lemma2_basic_list`), `decomposition_example`.
- **Section 5** (`lines 1048-1115`): `principalSupport`, `\label{lem:principal_support}`
  (`exists_min_cycle_le_of_mul_eq`, `unique_extension_of_support_subset_principalSupport`,
  `eq_of_eq_on_principalSupport_of_mem_solutions`),
  `principalSupport_eq_filter_not_mem_multiplesSet`.
- **Section 6** (`line 1128`): `filterByPadicVal_coeff_le_one`, `cycleDiv_coeff_le_one`,
  `solutions_subset_one_of_isBasic_of_coeff_le_one`, `solCount_le_one_of_coeff_le_one`.

## Formalization Notes

- **Section 4.3 (`lines 639, 656`)**: multiplicativity fails without disjointness of $p_i L_i$
  (`counterexample_solCount_ne_prod_of_isBasicDecomposition`); `IsDisjointDecomposition` repairs it
  (`solCount_eq_prod_of_isDisjointDecomposition`).
- **Section 4.3 (`lines 1002-1027`)**: without `A ∣ B`, `(C_6, 4 C_{12} + C_{18})` has no
  consistent split (`not_exists_consistentSplit_four_cycle_twelve_add_eighteen`); `A ∣ B` repairs
  `decomposition_succ_of_not_isBasic_of_dvd` and `exists_basic_disjointDecomposition_of_dvd`.
- **Section 5 (`line 1102`)**: `IsConsistent A B` with `1 ∈ B.support` gives `solCount ≤ 1`
  (`solCount_le_one_of_isConsistent_of_one_mem`), not `solCount = 1`
  (`not_solCount_eq_one_of_isConsistent_of_one_mem`).
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

/-! ### Private Arithmetic, Support, and Finset Helpers -/

private lemma size_nsmul_eq (n : ℕ) (A : CycleSum) : (n • A).size = n * A.size := by
  rw [map_nsmul, smul_eq_mul]

private lemma isInstance_of_size_pos {A B : CycleSum} (hA : 0 < A.size) (hB : 0 < B.size) :
    IsInstance A B := isInstance_iff.mpr ⟨fun h ↦ by simp [h] at hA, fun h ↦ by simp [h] at hB⟩

private lemma pos_of_isConsistent_left {A B : CycleSum} (hc : IsConsistent A B) : 0 < A.size :=
  Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp (isConsistent_iff.mp hc).1).1)

private lemma pos_of_isConsistent_right {A B : CycleSum} (hc : IsConsistent A B) : 0 < B.size :=
  Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp (isConsistent_iff.mp hc).1).2)

private lemma lcm_mul_left_of_not_dvd {p a y : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ a) :
    Nat.lcm a (p * y) = p * Nat.lcm a y := by
  by_cases ha : a = 0; · subst ha; exact absurd (dvd_zero p) hndvd
  have hgcd : Nat.gcd a (p * y) = Nat.gcd a y :=
    ((hp.coprime_iff_not_dvd).mpr hndvd).symm.symm.gcd_mul_left_cancel_right y
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero ha))
  calc Nat.gcd a y * Nat.lcm a (p * y) = Nat.gcd a (p * y) * Nat.lcm a (p * y) := by rw [hgcd]
    _ = p * (a * y) := by rw [Nat.gcd_mul_lcm]; ring
    _ = Nat.gcd a y * (p * Nat.lcm a y) := by rw [← Nat.gcd_mul_lcm a y]; ring

private lemma mul_le_div_iff_le_div {p a b' x' : ℕ} (hp : 0 < p) (ha : 0 < a) :
    p * x' ≤ (p * b') / a ↔ x' ≤ b' / a := by
  rw [Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le ha,
    show p * x' * a = p * (x' * a) by ring, Nat.mul_le_mul_left_iff hp]

private lemma divFinset_one (I : Finset ℕ) : divFinset I 1 = I := by
  ext m; simp only [mem_divFinset, one_dvd, Nat.div_one, true_and, exists_eq_right]

private lemma mem_support_cycleDiv_iff {B : CycleSum} {p m : ℕ} (hp : 0 < p) :
    m ∈ (cycleDiv B p).support ↔ p * m ∈ B.support := by
  rw [support_cycleDiv B hp, mem_divFinset]
  exact ⟨fun ⟨_, hi, hpi, h⟩ ↦ h ▸ (Nat.mul_div_cancel' hpi).symm ▸ hi,
    fun hm ↦ ⟨p * m, hm, dvd_mul_right p m, Nat.mul_div_right m hp⟩⟩

private lemma divFinset_mul (I : Finset ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    divFinset (divFinset I p) q = divFinset I (p * q) := by
  ext m; simp only [mem_divFinset]; constructor
  · rintro ⟨_, ⟨i, hi, ⟨k, rfl⟩, rfl⟩, ⟨r, hr⟩, rfl⟩; rw [Nat.mul_div_right k hp] at hr; subst hr
    exact ⟨p * (q * r), hi, ⟨r, by ring⟩, by
      rw [Nat.mul_div_right _ hp, Nat.mul_div_right _ hq, ← mul_assoc,
        Nat.mul_div_right _ (Nat.mul_pos hp hq)]⟩
  · rintro ⟨_, hi, ⟨r, rfl⟩, rfl⟩; exact ⟨q * r, ⟨p * q * r, hi, ⟨q * r, by ring⟩, by
        rw [show p * q * r = p * (q * r) by ring, Nat.mul_div_right _ hp]⟩, dvd_mul_right q r,
      by rw [Nat.mul_div_right r hq, Nat.mul_div_right r (Nat.mul_pos hp hq)]⟩

private lemma scaleFinset_mul (p q : ℕ) (I : Finset ℕ) :
    scaleFinset p (scaleFinset q I) = scaleFinset (p * q) I := by
  ext m; simp only [mem_scaleFinset]; exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h ▸ by ring⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨q * i, ⟨i, hi, rfl⟩, h ▸ by ring⟩⟩

private lemma scaleFinset_mono {k : ℕ} {I J : Finset ℕ} (h : I ⊆ J) :
    scaleFinset k I ⊆ scaleFinset k J := fun _ hm ↦ by
  obtain ⟨i, hi, rfl⟩ := mem_scaleFinset.mp hm; exact mem_scaleFinset.mpr ⟨i, h hi, rfl⟩

private lemma disjoint_scaleFinset {k : ℕ} (hk : 0 < k) {I J : Finset ℕ} (h : Disjoint I J) :
    Disjoint (scaleFinset k I) (scaleFinset k J) := by
  rw [Finset.disjoint_left]; intro _ hmI hmJ
  obtain ⟨i, hi, rfl⟩ := mem_scaleFinset.mp hmI; obtain ⟨j, hj, heq⟩ := mem_scaleFinset.mp hmJ
  exact Finset.disjoint_left.mp h hi (Nat.mul_left_cancel hk heq ▸ hj)

private lemma scaleCycleFinset_one (S : Finset CycleSum) : scaleCycleFinset S 1 = S := by
  ext X; simp only [mem_scaleCycleFinset, cycleScale_one, exists_eq_right]

private lemma scaleCycleFinset_scaleCycleFinset (S : Finset CycleSum) (p q : ℕ) :
    scaleCycleFinset (scaleCycleFinset S q) p = scaleCycleFinset S (p * q) := by
  ext X; simp only [mem_scaleCycleFinset]
  exact ⟨fun ⟨_, ⟨Y, hY, rfl⟩, h⟩ ↦ ⟨Y, hY, h ▸ by rw [cycleScale_mul, mul_comm q p]⟩,
    fun ⟨Y, hY, h⟩ ↦ ⟨cycleScale Y q, ⟨Y, hY, rfl⟩, h ▸ by rw [cycleScale_mul, mul_comm q p]⟩⟩

private lemma scaleCycleFinset_addCycleFinset (S₁ S₂ : Finset CycleSum) (p : ℕ) :
    scaleCycleFinset (addCycleFinset S₁ S₂) p =
      addCycleFinset (scaleCycleFinset S₁ p) (scaleCycleFinset S₂ p) := by
  ext X; simp only [mem_scaleCycleFinset, mem_addCycleFinset]
  exact ⟨fun ⟨_, ⟨A, hA, B, hB, rfl⟩, h⟩ ↦
      ⟨cycleScale A p, ⟨A, hA, rfl⟩, cycleScale B p, ⟨B, hB, rfl⟩, h ▸ (cycleScale_add A B p).symm⟩,
    fun ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, h⟩ ↦
      ⟨A + B, ⟨A, hA, B, hB, rfl⟩, h ▸ cycleScale_add A B p⟩⟩

private lemma dvdAll_support_of_isConsistent {A B : CycleSum} {d : ℕ}
    (hc : IsConsistent A B) (hdvd : DvdAll d (instanceSupport A B)) : DvdAll d B.support := by
  rw [dvdAll_iff]; intro b hb; rw [← (isConsistent_iff.mp hc).2, mem_lcmFinset] at hb
  obtain ⟨a, _, x, hx, rfl⟩ := hb; exact dvd_trans (hdvd x hx) (Nat.dvd_lcm_right a x)

private lemma dvdAll_support_cycleScale {X' : CycleSum} {p : ℕ} (hp : 0 < p) :
    DvdAll p (cycleScale X' p).support := by
  rw [dvdAll_iff, support_cycleScale X' hp]; intro m hm
  obtain ⟨i, _, rfl⟩ := mem_scaleFinset.mp hm; exact dvd_mul_right p i

private lemma dvdAll_support_mul_right (A X : CycleSum) {p : ℕ} (hdvd : DvdAll p X.support) :
    DvdAll p (A * X).support := by
  rw [dvdAll_iff, support_mul]; intro m hm; obtain ⟨a, _, x, hx, rfl⟩ := mem_lcmFinset.mp hm
  exact dvd_trans (hdvd x hx) (Nat.dvd_lcm_right a x)

private lemma eq_of_add_eq_add_of_support_subset_of_disjoint {S₁ S₂ : Finset ℕ}
    {U₁ U₂ V₁ V₂ : CycleSum} (hU1 : U₁.support ⊆ S₁) (hV1 : V₁.support ⊆ S₁)
    (hU2 : U₂.support ⊆ S₂) (hV2 : V₂.support ⊆ S₂)
    (heq : U₁ + U₂ = V₁ + V₂) (hdisj : Disjoint S₁ S₂) : U₁ = V₁ ∧ U₂ = V₂ := by
  have h1 : U₁ = V₁ := by
    apply ext_coeff_all; intro l; have hc : U₁.coeff l + U₂.coeff l = V₁.coeff l + V₂.coeff l := by
      rw [← coeff_add, ← coeff_add, heq]
    by_cases hl : l ∈ S₁
    · have hl2 := Finset.disjoint_left.mp hdisj hl
      have := coeff_eq_zero_of_notMem_support fun h ↦ hl2 (hU2 h)
      have := coeff_eq_zero_of_notMem_support fun h ↦ hl2 (hV2 h); omega
    · have := coeff_eq_zero_of_notMem_support fun h ↦ hl (hU1 h)
      have := coeff_eq_zero_of_notMem_support fun h ↦ hl (hV1 h); omega
  refine ⟨h1, add_left_cancel (h1 ▸ heq)⟩

private lemma coeff_sum {α : Type*} (s : Finset α) (f : α → CycleSum) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_cycle_ne {a b : ℕ} (h : b ≠ a) : (cycle a).coeff b = 0 := by
  rw [coeff_cycle]; split_ifs with hc
  · exact absurd hc.2 h
  · rfl

private lemma eq_sum_coeff_smul_cycle {X : CycleSum} {S : Finset ℕ} (hS : X.support ⊆ S) :
    X = ∑ l ∈ S, X.coeff l • cycle l := by
  classical
  apply ext_coeff; intro m hm; have hmpos : 0 < m := Nat.pos_of_ne_zero hm; rw [coeff_sum]
  have hterm : ∀ l ∈ S, (X.coeff l • cycle l).coeff m = if l = m then X.coeff m else 0 := by
    intro l _; by_cases hlm : l = m
    · subst hlm; rw [coeff_nsmul, coeff_cycle_self hmpos, mul_one, ite_eq_left rfl]
    · rw [coeff_nsmul, coeff_cycle_ne (Ne.symm hlm), mul_zero, ite_eq_right hlm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmS
  · rfl
  · exact coeff_eq_zero_of_notMem_support fun h ↦ hmS (hS h)

private lemma instanceSupport_cycle_eq_filter (a : ℕ) (ha : 0 < a) (B : CycleSum)
    (n : ℕ) (hn : B.size / a = n) (S : Finset ℕ) (hS : B.support = S) :
    instanceSupport (cycle a) B = (Finset.Icc 1 n).filter (fun x ↦ Nat.lcm a x ∈ S) := by
  ext x; rw [mem_instanceSupport, size_cycle, hn, support_cycle_pos ha, hS, Finset.mem_filter,
    Finset.mem_Icc, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h (mem_lcmFinset.mpr
    ⟨a, Finset.mem_singleton_self a, x, Finset.mem_singleton_self x, rfl⟩), fun h m hm ↦ ?_⟩
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_lcmFinset.mp hm
  rwa [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

private lemma card_pair_ne_of_coeff {X Y : CycleSum} (l : ℕ) (h : X.coeff l ≠ Y.coeff l) :
    ({X, Y} : Finset CycleSum).card = 2 :=
  Finset.card_pair fun heq ↦ h (congrArg (fun Z : CycleSum ↦ Z.coeff l) heq)

private lemma exists_prime_dvd_mem_support_of_dvd_finsetLcm {A : CycleSum} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ finsetLcm A.support) : ∃ a ∈ A.support, p ∣ a := by
  have hind : ∀ I : Finset ℕ, p ∣ finsetLcm I → ∃ a ∈ I, p ∣ a := by
    intro I hI; induction I using Finset.induction with
    | empty => rw [finsetLcm_empty] at hI; exact absurd (Nat.dvd_one.mp hI) hp.ne_one
    | insert a s _ ih =>
      rw [show finsetLcm (insert a s) = Nat.lcm a (finsetLcm s) from Finset.lcm_insert] at hI
      rcases hp.dvd_mul.mp (dvd_trans hI (Nat.lcm_dvd_mul a (finsetLcm s))) with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨i, his, hip⟩ := ih hs; exact ⟨i, Finset.mem_insert_of_mem his, hip⟩
  exact hind A.support hdvd

private lemma isBasic_smul_cycle_same {c d l : ℕ} (hc : 0 < c) (hd : 0 < d) (hl : 0 < l) :
    IsBasic (c • cycle l) (d • cycle l) := by
  rw [isBasic_iff]
  refine ⟨isInstance_of_size_pos (by rw [size_nsmul_eq, size_cycle]; exact mul_pos hc hl)
    (by rw [size_nsmul_eq, size_cycle]; exact mul_pos hd hl), fun b hb ↦ ?_⟩
  rw [support_nsmul_pos hd, support_cycle_pos hl, Finset.mem_singleton] at hb
  rw [hb, support_nsmul_pos hc, support_cycle_pos hl, finsetLcm_singleton]

/-! ### Section 4.2: Instance Reduction -/

/-- Full reduction $(A \boxslash d, B \oslash d)$ of an instance $(A, B)$ by
$d = \gcd L(A, B)$. -/
noncomputable def reduceInstance (A B : CycleSum) : CycleSum × CycleSum :=
  (cycleContract A (finsetGcd (instanceSupport A B)),
    cycleDiv B (finsetGcd (instanceSupport A B)))

/-- Explicit definition of `reduceInstance A B`. -/
theorem reduceInstance_def (A B : CycleSum) : reduceInstance A B =
    (cycleContract A (finsetGcd (instanceSupport A B)),
      cycleDiv B (finsetGcd (instanceSupport A B))) := rfl

/-- Single-prime instance reduction: if `(A, B)` is consistent,
`p` is prime, and `p` divides every element of `L(A, B)`, then `(A ⊠ p, B ⊘ p)` is consistent
with support `L(A, B) / p`, `sol(A, B) = sol(A ⊠ p, B ⊘ p) ⊗ p`, `solCount A B = solCount A' B'`,
`|A'| = |A|`, `lcm L(A') ∣ lcm L(A)`, and `|B'| ≤ |B|`. -/
theorem reduceInstancePrime_spec {A B : CycleSum} {p : ℕ}
    (hc : IsConsistent A B) (hp : p.Prime) (hdvd : DvdAll p (instanceSupport A B)) :
  let A' := cycleContract A p; let B' := cycleDiv B p
  IsConsistent A' B' ∧ instanceSupport A' B' = divFinset (instanceSupport A B) p ∧
    solutions A B = scaleCycleFinset (solutions A' B') p ∧ solCount A B = solCount A' B' ∧
    A'.size = A.size ∧ finsetLcm A'.support ∣ finsetLcm A.support ∧ B'.size ≤ B.size := by
  intro A' B'; have hA : A ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).1
  have hB : B ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).2
  have hApos := pos_of_isConsistent_left hc; have hdvdB := dvdAll_support_of_isConsistent hc hdvd
  have hA' := cycleContract_ne_zero hp.pos hA
  have hB' := cycleDiv_ne_zero_of_dvdAll hp.pos hB hdvdB
  have hAsz' := size_cycleContract A hp.pos
  have hBscale := cycleScale_cycleDiv (A := B) hp.pos hdvdB
  have hBsz : B.size = p * B'.size := by rw [← size_cycleScale B' p, hBscale]
  have hsuppA' : ∀ a, a ∈ A'.support ↔ (a ∈ A.support ∧ ¬ p ∣ a) ∨ p * a ∈ A.support := fun a ↦ by
    change a ∈ (cycleContract A p).support ↔ _
    rw [cycleContract_prime A hp, support_cycleContractPrime hp]
  have hsuppL : instanceSupport A' B' = divFinset (instanceSupport A B) p := by
    ext y; rw [mem_instanceSupport, mem_divFinset]; constructor
    · rintro ⟨hypos, hyle, hsub⟩
      refine ⟨p * y, mem_instanceSupport.mpr ⟨Nat.mul_pos hp.pos hypos, ?_, ?_⟩,
        dvd_mul_right p y, Nat.mul_div_right y hp.pos⟩
      · rw [hAsz'] at hyle; rw [hBsz, mul_le_div_iff_le_div hp.pos hApos]; exact hyle
      · intro m hm; obtain ⟨a, ha, z, hz, rfl⟩ := mem_lcmFinset.mp hm
        rw [Finset.mem_singleton.mp hz]; by_cases hpa : p ∣ a
        · obtain ⟨a', rfl⟩ := hpa
          have hm' := hsub (mem_lcmFinset.mpr
            ⟨a', (hsuppA' a').mpr (Or.inr ha), y, Finset.mem_singleton_self y, rfl⟩)
          rwa [mem_support_cycleDiv_iff hp.pos, ← Nat.lcm_mul_left] at hm'
        · have hm' := hsub (mem_lcmFinset.mpr
            ⟨a, (hsuppA' a).mpr (Or.inl ⟨ha, hpa⟩), y, Finset.mem_singleton_self y, rfl⟩)
          rwa [mem_support_cycleDiv_iff hp.pos, ← lcm_mul_left_of_not_dvd hp hpa] at hm'
    · rintro ⟨x, hx, ⟨y', rfl⟩, rfl⟩; rw [Nat.mul_div_right y' hp.pos]
      obtain ⟨hxpos, hxle, hxsub⟩ := mem_instanceSupport.mp hx
      refine ⟨Nat.pos_of_mul_pos_left hxpos, ?_, ?_⟩
      · rw [hAsz']; rw [hBsz, mul_le_div_iff_le_div hp.pos hApos] at hxle; exact hxle
      · intro m hm; obtain ⟨a, ha, z, hz, rfl⟩ := mem_lcmFinset.mp hm
        rw [Finset.mem_singleton.mp hz, mem_support_cycleDiv_iff hp.pos]
        rcases (hsuppA' a).mp ha with ⟨haA, hndvd⟩ | hpaA
        · rw [← lcm_mul_left_of_not_dvd hp hndvd]
          exact hxsub (mem_lcmFinset.mpr ⟨a, haA, p * y', Finset.mem_singleton_self _, rfl⟩)
        · rw [← Nat.lcm_mul_left]; exact hxsub (mem_lcmFinset.mpr
            ⟨p * a, hpaA, p * y', Finset.mem_singleton_self _, rfl⟩)
  have hcons' : IsConsistent A' B' := by
    rw [isConsistent_iff]; refine ⟨isInstance_iff.mpr ⟨hA', hB'⟩,
      Finset.Subset.antisymm (lcmFinset_support_instanceSupport_subset A' B') ?_⟩
    intro b' hb'; have hpb' : p * b' ∈ B.support := (mem_support_cycleDiv_iff hp.pos).mp hb'
    rw [← (isConsistent_iff.mp hc).2, mem_lcmFinset] at hpb'
    obtain ⟨a, ha, x, hx, hlcm_eq⟩ := hpb'; have hpx : p ∣ x := hdvd x hx
    have hx' : x / p ∈ instanceSupport A' B' := hsuppL ▸ mem_divFinset.mpr ⟨x, hx, hpx, rfl⟩
    rw [mem_lcmFinset]; by_cases hpa : p ∣ a
    · obtain ⟨a', rfl⟩ := hpa
      refine ⟨a', (hsuppA' a').mpr (Or.inr ha), x / p, hx', Nat.mul_left_cancel hp.pos ?_⟩
      rw [← Nat.lcm_mul_left, Nat.mul_div_cancel' hpx, hlcm_eq]
    · refine ⟨a, (hsuppA' a).mpr (Or.inl ⟨ha, hpa⟩), x / p, hx', Nat.mul_left_cancel hp.pos ?_⟩
      rw [← lcm_mul_left_of_not_dvd hp hpa, Nat.mul_div_cancel' hpx, hlcm_eq]
  have hsol : solutions A B = scaleCycleFinset (solutions A' B') p := by
    ext X; rw [mem_solutions_iff hA, mem_scaleCycleFinset]; constructor
    · intro hAX; have hXmem : X ∈ solutions A B := (mem_solutions_iff hA).mpr hAX
      have hdvdX : DvdAll p X.support := fun l hl ↦
        hdvd l (support_subset_instanceSupport_of_mem_solutions hA hXmem hl)
      refine ⟨cycleDiv X p, (mem_solutions_iff hA').mpr ?_, cycleScale_cycleDiv hp.pos hdvdX⟩
      change cycleContract A p * cycleDiv X p = cycleDiv B p
      rw [cycleContract_mul_cycleDiv_of_prime A hp hdvdX, hAX]
    · rintro ⟨X', hX', rfl⟩; rw [mem_solutions_iff hA'] at hX'
      have hdvdX := dvdAll_support_cycleScale (X' := X') hp.pos
      have hdiv_eq : cycleDiv (A * cycleScale X' p) p = cycleDiv B p := by
        rw [← cycleContract_mul_cycleDiv_of_prime A hp hdvdX, cycleDiv_cycleScale X' hp.pos]
        exact hX'
      calc A * cycleScale X' p = cycleScale (cycleDiv (A * cycleScale X' p) p) p :=
            (cycleScale_cycleDiv hp.pos (dvdAll_support_mul_right A _ hdvdX)).symm
        _ = B := hdiv_eq ▸ hBscale
  exact ⟨hcons', hsuppL, hsol,
    by rw [solCount_def, solCount_def, hsol, card_scaleCycleFinset _ hp.pos], hAsz',
    finsetLcm_support_cycleContract_dvd A hp.pos,
    by rw [hBsz]; exact Nat.le_mul_of_pos_left _ hp.pos⟩

private lemma reduceInstance_of_dvdAll :
    ∀ d : ℕ, 0 < d → ∀ {A B : CycleSum}, IsConsistent A B → DvdAll d (instanceSupport A B) →
      IsConsistent (cycleContract A d) (cycleDiv B d) ∧
      instanceSupport (cycleContract A d) (cycleDiv B d) = divFinset (instanceSupport A B) d ∧
      solutions A B = scaleCycleFinset (solutions (cycleContract A d) (cycleDiv B d)) d ∧
      solCount A B = solCount (cycleContract A d) (cycleDiv B d) ∧
      (cycleContract A d).size = A.size ∧
      finsetLcm (cycleContract A d).support ∣ finsetLcm A.support ∧
      (cycleDiv B d).size ≤ B.size := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd A B hc hdvd; rcases eq_or_ne d 1 with rfl | hd1
    · rw [cycleContract_one, cycleDiv_one]
      exact ⟨hc, (divFinset_one _).symm, (scaleCycleFinset_one _).symm, rfl, rfl, dvd_rfl, le_rfl⟩
    · let p := d.minFac; have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d; let q := d / p
      have hpq : p * q = d := Nat.mul_div_cancel' hpd
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
      obtain ⟨hc₁, hsupp₁, hsol₁, hcnt₁, hAsz₁, hlcm₁, hBsz₁⟩ :=
        reduceInstancePrime_spec hc hp (fun x hx ↦ dvd_trans hpd (hdvd x hx))
      have hdvd_q : DvdAll q (instanceSupport (cycleContract A p) (cycleDiv B p)) := by
        rw [hsupp₁, dvdAll_iff]; intro y hy; obtain ⟨x, hx, hpx, rfl⟩ := mem_divFinset.mp hy
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp
          (by rw [hpq, Nat.mul_div_cancel' hpx]; exact hdvd x hx)
      obtain ⟨hc₂, hsupp₂, hsol₂, hcnt₂, hAsz₂, hlcm₂, hBsz₂⟩ :=
        ih q (Nat.div_lt_self hd hp.one_lt) hq_pos hc₁ hdvd_q
      have hCeq : cycleContract (cycleContract A p) q = cycleContract A d := by
        rw [cycleContract_mul A hp.pos hq_pos, hpq]
      have hDeq : cycleDiv (cycleDiv B p) q = cycleDiv B d := by rw [cycleDiv_mul B p q, hpq]
      rw [hCeq] at hc₂ hsupp₂ hsol₂ hcnt₂ hAsz₂ hlcm₂
      rw [hDeq] at hc₂ hsupp₂ hsol₂ hcnt₂ hBsz₂
      refine ⟨hc₂, ?_, ?_, hcnt₁.trans hcnt₂, hAsz₂.trans hAsz₁, dvd_trans hlcm₂ hlcm₁,
        hBsz₂.trans hBsz₁⟩
      · rw [hsupp₂, hsupp₁, divFinset_mul _ hp.pos hq_pos, hpq]
      · rw [hsol₁, hsol₂, scaleCycleFinset_scaleCycleFinset, hpq]

/-- Full instance reduction: for any consistent instance
`(A, B)`, setting `d = gcd L(A, B)` and `(A', B') = reduceInstance A B` gives `0 < d`, a consistent
and compact instance `(A', B')` with `L(A', B') = L(A, B) / d`, `sol(A, B) = sol(A', B') ⊗ d`,
`solCount A B = solCount A' B'`, `|A'| = |A|`, `lcm L(A') ∣ lcm L(A)`, and `|B'| ≤ |B|`. -/
theorem reduceInstance_spec {A B : CycleSum} (hc : IsConsistent A B) :
    let d := finsetGcd (instanceSupport A B)
    let A' := (reduceInstance A B).1; let B' := (reduceInstance A B).2
    0 < d ∧ IsConsistent A' B' ∧ IsCompact A' B' ∧
      instanceSupport A' B' = divFinset (instanceSupport A B) d ∧
      solutions A B = scaleCycleFinset (solutions A' B') d ∧
      solCount A B = solCount A' B' ∧ A'.size = A.size ∧
      finsetLcm A'.support ∣ finsetLcm A.support ∧ B'.size ≤ B.size := by
  intro d A' B'
  have hd_pos : 0 < d := finsetGcd_pos (nonempty_instanceSupport_of_isConsistent hc)
    fun x hx ↦ pos_of_mem_instanceSupport hx
  have hdvd : DvdAll d (instanceSupport A B) := dvdAll_iff_dvd_finsetGcd.mpr dvd_rfl
  obtain ⟨hc', hsupp', hsol', hcnt', hAsz', hlcm', hBsz'⟩ :=
    reduceInstance_of_dvdAll d hd_pos hc hdvd
  have hcomp' : IsCompact A' B' := by
    rw [isCompact_iff]; refine ⟨(isConsistent_iff.mp hc').1, ?_⟩
    rw [show instanceSupport A' B' = divFinset (instanceSupport A B) d from hsupp']
    have hmul_dvd : d * finsetGcd (divFinset (instanceSupport A B) d) ∣ d := by
      change d * finsetGcd (divFinset (instanceSupport A B) d) ∣ finsetGcd (instanceSupport A B)
      rw [dvd_finsetGcd_iff]; intro x hx
      have hm := Nat.mul_dvd_mul_left d (finsetGcd_dvd (mem_divFinset.mpr ⟨x, hx, hdvd x hx, rfl⟩))
      rwa [Nat.mul_div_cancel' (hdvd x hx)] at hm
    exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hd_pos).mp (by simpa using hmul_dvd))
  exact ⟨hd_pos, hc', hcomp', hsupp', hsol', hcnt', hAsz', hlcm', hBsz'⟩

/-- Source example (`\label{ex:reduction}`, `lines 853-883`): reduction of `(C_6, 8 C_{12})` is
`(2 C_3, 8 C_3)`, with `sol(2 C_3, 8 C_3) = {4 C_1, C_1 + C_3}` and
`sol(C_6, 8 C_{12}) = {4 C_4, C_4 + C_{12}}`. -/
theorem reduceInstance_example :
    reduceInstance (cycle 6) (8 • cycle 12) = (2 • cycle 3, 8 • cycle 3) ∧
      solutions (2 • cycle 3) (8 • cycle 3) = {4 • cycle 1, cycle 1 + cycle 3} ∧
      solutions (cycle 6) (8 • cycle 12) = {4 • cycle 4, cycle 4 + cycle 12} := by
  have hL : instanceSupport (cycle 6) (8 • cycle 12) = {4, 12} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 16
      (by simp only [size_nsmul_eq, size_cycle]) {12}
      (by rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)])]; decide
  have hgcd : finsetGcd (instanceSupport (cycle 6) (8 • cycle 12)) = 4 := by rw [hL]; decide
  have hA' : cycleContract (cycle 6) 4 = 2 • cycle 3 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, ← cycleContract_mul _ (by decide) (by decide),
      cycleContract_prime _ Nat.prime_two, cycleContract_prime (cycle 6) Nat.prime_two,
      cycleContractPrime_cycle 6 2 (by decide), ite_eq_left (by decide),
      cycleContractPrime_nsmul, cycleContractPrime_cycle 3 2 (by decide), ite_eq_right (by decide)]
  have hB' : cycleDiv (8 • cycle 12) 4 = 8 • cycle 3 := by
    rw [cycleDiv_nsmul, cycleDiv_cycle, ite_eq_left ⟨by decide, by decide⟩]
  have hred : reduceInstance (cycle 6) (8 • cycle 12) = (2 • cycle 3, 8 • cycle 3) := by
    rw [reduceInstance_def, hgcd, hA', hB']
  have hsol := split_example_spec.2.2.1
  have hspec := reduceInstance_spec (isConsistentSplit_iff.mp split_example_spec.1).2.1
  rw [hred, hgcd] at hspec; refine ⟨hred, ?_, hsol⟩
  have hsol' := cycleScale_injective (p := 4) (by decide)
  ext X'; rw [← hsol'.mem_finset_image, show (solutions (2 • cycle 3) (8 • cycle 3)).image
      (cycleScale · 4) = scaleCycleFinset (solutions (2 • cycle 3) (8 • cycle 3)) 4 from rfl,
    ← hspec.2.2.2.2.1, hsol, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  rw [← show cycleScale (4 • cycle 1) 4 = 4 • cycle 4 by rw [cycleScale_nsmul, cycleScale_cycle],
    ← show cycleScale (cycle 1 + cycle 3) 4 = cycle 4 + cycle 12 by
      rw [cycleScale_add, cycleScale_cycle, cycleScale_cycle], hsol'.eq_iff, hsol'.eq_iff]

/-! ### Section 4.3: Decomposition Theory -/

@[simp] private lemma addCycleFinset_singleton_zero_right (S : Finset CycleSum) :
    addCycleFinset S {0} = S := by
  ext X; simp only [mem_addCycleFinset, Finset.mem_singleton, exists_eq_left, add_zero,
    exists_eq_right]

@[simp] private lemma addCycleFinset_singleton_zero_left (S : Finset CycleSum) :
    addCycleFinset {0} S = S := by
  ext X; simp only [mem_addCycleFinset, Finset.mem_singleton, exists_eq_left, zero_add,
    exists_eq_right]

private lemma addCycleFinset_assoc (S₁ S₂ S₃ : Finset CycleSum) :
    addCycleFinset (addCycleFinset S₁ S₂) S₃ = addCycleFinset S₁ (addCycleFinset S₂ S₃) := by
  ext X; simp only [mem_addCycleFinset]; constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩
    exact ⟨A, hA, B + C, ⟨B, hB, C, hC, rfl⟩, (add_assoc A B C).symm⟩
  · rintro ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, rfl⟩
    exact ⟨A + B, ⟨A, hA, B, hB, rfl⟩, C, hC, add_assoc A B C⟩

private lemma addCycleFinset_empty_iff {S₁ S₂ : Finset CycleSum} :
    addCycleFinset S₁ S₂ = ∅ ↔ S₁ = ∅ ∨ S₂ = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_addCycleFinset, not_exists, not_and]
  constructor
  · intro h; by_cases h1 : ∃ A, A ∈ S₁
    · obtain ⟨A, hA⟩ := h1; exact Or.inr fun B hB ↦ h (A + B) A hA B hB rfl
    · push Not at h1; exact Or.inl h1
  · rintro (h1 | h2) X A hA B hB _
    · exact h1 A hA
    · exact h2 B hB

private lemma scaleCycleFinset_empty_iff {S : Finset CycleSum} {p : ℕ} :
    scaleCycleFinset S p = ∅ ↔ S = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_scaleCycleFinset, not_exists, not_and]
  exact ⟨fun h A hA ↦ h (cycleScale A p) A hA rfl, fun h _ A hA _ ↦ h A hA⟩

/-- Sum-of-scaled-solutions operator
$\sum_{i=1}^k (\mathrm{Sol}(A_i, B_i) \otimes p_i)$ over a list of triples `(A_i, B_i, p_i)`. -/
noncomputable def sumScaleSolutions (L : List (CycleSum × CycleSum × ℕ)) : Finset CycleSum :=
  L.foldr (fun t acc ↦ addCycleFinset (scaleCycleFinset (solutions t.1 t.2.1) t.2.2) acc) {0}

/-- Evaluation of `sumScaleSolutions` on the empty list. -/
@[simp] theorem sumScaleSolutions_nil : sumScaleSolutions [] = {0} := rfl

/-- Evaluation of `sumScaleSolutions` on `t :: L`. -/
@[simp] theorem sumScaleSolutions_cons (t : CycleSum × CycleSum × ℕ)
    (L : List (CycleSum × CycleSum × ℕ)) : sumScaleSolutions (t :: L) =
      addCycleFinset (scaleCycleFinset (solutions t.1 t.2.1) t.2.2) (sumScaleSolutions L) := rfl

/-- Evaluation of `sumScaleSolutions` on a singleton `[t]`. -/
theorem sumScaleSolutions_singleton (t : CycleSum × CycleSum × ℕ) :
    sumScaleSolutions [t] = scaleCycleFinset (solutions t.1 t.2.1) t.2.2 := by simp

/-- Evaluation of `sumScaleSolutions` on list concatenation `L₁ ++ L₂`. -/
theorem sumScaleSolutions_append (L₁ L₂ : List (CycleSum × CycleSum × ℕ)) :
    sumScaleSolutions (L₁ ++ L₂) =
      addCycleFinset (sumScaleSolutions L₁) (sumScaleSolutions L₂) := by
  induction L₁ with
  | nil => simp
  | cons t L₁ ih =>
    rw [List.cons_append, sumScaleSolutions_cons, sumScaleSolutions_cons, ih, addCycleFinset_assoc]

private lemma sumScaleSolutions_eq_empty_of_mem {L : List (CycleSum × CycleSum × ℕ)}
    {t : CycleSum × CycleSum × ℕ} (ht : t ∈ L) (hsol : solutions t.1 t.2.1 = ∅) :
    sumScaleSolutions L = ∅ := by
  induction L with
  | nil => exact absurd ht List.not_mem_nil
  | cons s L ih =>
    rw [sumScaleSolutions_cons, addCycleFinset_empty_iff]
    rcases List.mem_cons.mp ht with rfl | htL
    · exact Or.inl (scaleCycleFinset_empty_iff.mpr hsol)
    · exact Or.inr (ih htL)

/-- A list `L` of triples `(A_i, B_i, p_i)` is a decomposition of `(A, B)` if `L ≠ []`, each
`(A_i, B_i)` is compact and consistent with `0 < p_i`, each satisfies `|A_i| = |A|` and
`lcm L(A_i) ∣ lcm L(A)`, `∑ |B_i| ≤ |B|`, and `sol(A, B) = sumScaleSolutions L`. -/
def IsDecomposition (A B : CycleSum) (L : List (CycleSum × CycleSum × ℕ)) : Prop :=
  L ≠ [] ∧ (∀ t ∈ L, IsCompact t.1 t.2.1 ∧ IsConsistent t.1 t.2.1 ∧ 0 < t.2.2) ∧
    (∀ t ∈ L, t.1.size = A.size ∧ finsetLcm t.1.support ∣ finsetLcm A.support) ∧
    (L.map (fun t ↦ t.2.1.size)).sum ≤ B.size ∧ solutions A B = sumScaleSolutions L

/-- Characterization of `IsDecomposition A B L`. -/
theorem isDecomposition_iff {A B : CycleSum} {L : List (CycleSum × CycleSum × ℕ)} :
    IsDecomposition A B L ↔
      L ≠ [] ∧ (∀ t ∈ L, IsCompact t.1 t.2.1 ∧ IsConsistent t.1 t.2.1 ∧ 0 < t.2.2) ∧
        (∀ t ∈ L, t.1.size = A.size ∧ finsetLcm t.1.support ∣ finsetLcm A.support) ∧
        (L.map (fun t ↦ t.2.1.size)).sum ≤ B.size ∧ solutions A B = sumScaleSolutions L := Iff.rfl

/-- A decomposition `L` of `(A, B)` is basic if every `(A_i, B_i)` in `L` is basic. -/
def IsBasicDecomposition (A B : CycleSum) (L : List (CycleSum × CycleSum × ℕ)) : Prop :=
  IsDecomposition A B L ∧ ∀ t ∈ L, IsBasic t.1 t.2.1

/-- Characterization of `IsBasicDecomposition A B L`. -/
theorem isBasicDecomposition_iff {A B : CycleSum} {L : List (CycleSum × CycleSum × ℕ)} :
    IsBasicDecomposition A B L ↔ IsDecomposition A B L ∧ ∀ t ∈ L, IsBasic t.1 t.2.1 := Iff.rfl

/-- A decomposition `L` of `(A, B)` is disjoint if the scaled instance supports
`p_i L(A_i, B_i)` are pairwise disjoint along `L`. -/
def IsDisjointDecomposition (A B : CycleSum) (L : List (CycleSum × CycleSum × ℕ)) : Prop :=
  IsDecomposition A B L ∧ L.Pairwise (fun t₁ t₂ ↦
    Disjoint (scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1))
      (scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1)))

/-- Characterization of `IsDisjointDecomposition A B L`. -/
theorem isDisjointDecomposition_iff {A B : CycleSum} {L : List (CycleSum × CycleSum × ℕ)} :
    IsDisjointDecomposition A B L ↔ IsDecomposition A B L ∧ L.Pairwise (fun t₁ t₂ ↦
      Disjoint (scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1))
        (scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1))) := Iff.rfl

private noncomputable def listScaledSupport (L : List (CycleSum × CycleSum × ℕ)) : Finset ℕ :=
  L.foldr (fun t acc ↦ scaleFinset t.2.2 (instanceSupport t.1 t.2.1) ∪ acc) ∅

private lemma disjoint_listScaledSupport {S : Finset ℕ} {L : List (CycleSum × CycleSum × ℕ)}
    (h : ∀ t ∈ L, Disjoint S (scaleFinset t.2.2 (instanceSupport t.1 t.2.1))) :
    Disjoint S (listScaledSupport L) := by
  induction L with
  | nil => exact Finset.disjoint_empty_right S
  | cons t L ih =>
    change Disjoint S (scaleFinset t.2.2 (instanceSupport t.1 t.2.1) ∪ listScaledSupport L)
    exact Finset.disjoint_union_right.mpr
      ⟨h t List.mem_cons_self, ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)⟩

private lemma sumScaleSolutions_support_and_card (L : List (CycleSum × CycleSum × ℕ))
    (ht : ∀ t ∈ L, t.1 ≠ 0 ∧ 0 < t.2.2)
    (hpw : L.Pairwise (fun t₁ t₂ ↦ Disjoint (scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1))
      (scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1)))) :
    (∀ X ∈ sumScaleSolutions L, X.support ⊆ listScaledSupport L) ∧
      (sumScaleSolutions L).card = (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  induction L with
  | nil => refine ⟨fun X hX ↦ by simp_all, by simp⟩
  | cons t L ih =>
    obtain ⟨hL_supp, hL_card⟩ := ih (fun s hs ↦ ht s (List.mem_cons_of_mem t hs)) hpw.tail
    obtain ⟨ht0, htpos⟩ := ht t List.mem_cons_self
    have hdisj := disjoint_listScaledSupport (List.pairwise_cons.mp hpw).1
    have hSt_sub : ∀ X ∈ scaleCycleFinset (solutions t.1 t.2.1) t.2.2,
        X.support ⊆ scaleFinset t.2.2 (instanceSupport t.1 t.2.1) := fun X hX ↦ by
      obtain ⟨X', hX', rfl⟩ := mem_scaleCycleFinset.mp hX; rw [support_cycleScale X' htpos]
      exact scaleFinset_mono (support_subset_instanceSupport_of_mem_solutions ht0 hX')
    refine ⟨fun X hX ↦ ?_, ?_⟩
    · rw [sumScaleSolutions_cons, mem_addCycleFinset] at hX
      obtain ⟨X₁, hX₁, X₂, hX₂, rfl⟩ := hX; rw [support_add]
      exact Finset.union_subset_union (hSt_sub X₁ hX₁) (hL_supp X₂ hX₂)
    · rw [sumScaleSolutions_cons, List.map_cons, List.prod_cons, ← hL_card,
        solCount_def t.1 t.2.1, ← card_scaleCycleFinset (solutions t.1 t.2.1) htpos]
      change (Finset.image₂ (· + ·) (scaleCycleFinset (solutions t.1 t.2.1) t.2.2)
        (sumScaleSolutions L)).card = _
      rw [Finset.card_image₂_iff]; rintro ⟨X₁, Y₁⟩ h1 ⟨X₂, Y₂⟩ h2 hsum
      simp only [Set.mem_prod, Finset.mem_coe] at h1 h2
      obtain ⟨rfl, rfl⟩ := eq_of_add_eq_add_of_support_subset_of_disjoint
        (hSt_sub X₁ h1.1) (hSt_sub X₂ h2.1) (hL_supp Y₁ h1.2) (hL_supp Y₂ h2.2) hsum hdisj
      rfl

/-- Solution-count multiplicativity for disjoint decompositions: if `L` is a disjoint
decomposition of `(A, B)`, then `solCount A B = (L.map (fun t ↦ solCount t.1 t.2.1)).prod`. -/
theorem solCount_eq_prod_of_isDisjointDecomposition {A B : CycleSum}
    {L : List (CycleSum × CycleSum × ℕ)} (hd : IsDisjointDecomposition A B L) :
    solCount A B = (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  obtain ⟨hdec, hpw⟩ := isDisjointDecomposition_iff.mp hd
  obtain ⟨_, htriples, _, _, hsol⟩ := isDecomposition_iff.mp hdec; rw [solCount_def, hsol]
  exact (sumScaleSolutions_support_and_card L (fun t ht ↦
    ⟨(isInstance_iff.mp (isConsistent_iff.mp (htriples t ht).2.1).1).1, (htriples t ht).2.2⟩)
    hpw).2

/-- Counterexample showing that `IsBasicDecomposition` (the four bullets of Lemma 2) alone does
not imply `solCount A B = ∏ solCount A_i B_i`: on `(C_2, 4 C_2)` with
`L = [(C_2, 2 C_2, 1), (C_2, 2 C_2, 1)]`, `IsBasicDecomposition` holds yet `3 ≠ 4`. -/
theorem counterexample_solCount_ne_prod_of_isBasicDecomposition :
    let A := cycle 2; let B := 4 • cycle 2
    let L : List (CycleSum × CycleSum × ℕ) :=
      [(cycle 2, 2 • cycle 2, 1), (cycle 2, 2 • cycle 2, 1)]
    IsBasicDecomposition A B L ∧ L.length ≤ B.size ∧ solCount A B = 3 ∧
      (L.map (fun t ↦ solCount t.1 t.2.1)).prod = 4 ∧
      solCount A B ≠ (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  dsimp only; have h2ne : cycle 2 ≠ 0 := cycle_ne_zero (by decide)
  have hL : ∀ c, c = 2 ∨ c = 4 → instanceSupport (cycle 2) (c • cycle 2) = {1, 2} := fun c hc ↦ by
    have hcpos : 0 < c := by rcases hc with rfl | rfl <;> decide
    rw [instanceSupport_cycle_eq_filter 2 (by decide) _ c
      (by rw [size_nsmul_eq, size_cycle, Nat.mul_div_cancel _ (by decide)]) {2}
      (by rw [support_nsmul_pos hcpos, support_cycle_pos (by decide)])]
    rcases hc with rfl | rfl <;> decide
  have hL2 := hL 2 (Or.inl rfl); have hL4 := hL 4 (Or.inr rfl)
  have hc2 : IsConsistent (cycle 2) (2 • cycle 2) := by
    rw [isConsistent_iff, hL2]; refine ⟨isInstance_of_size_pos (by rw [size_cycle]; decide)
      (by rw [size_nsmul_eq, size_cycle]; decide), ?_⟩
    rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)]; decide
  have hcomp2 : IsCompact (cycle 2) (2 • cycle 2) :=
    isCompact_iff.mpr ⟨(isConsistent_iff.mp hc2).1, by rw [hL2]; decide⟩
  have hbasic2 : IsBasic (cycle 2) (2 • cycle 2) := by
    simpa only [one_smul] using isBasic_smul_cycle_same (c := 1) (d := 2) (l := 2)
      (by decide) (by decide) (by decide)
  have hmul21 : cycle 2 * cycle 1 = cycle 2 := by rw [← one_eq_cycle_one, mul_one]
  have hmul22 : cycle 2 * cycle 2 = 2 • cycle 2 := by
    rw [cycle_mul_cycle (by decide) (by decide)]; rfl
  have hsol_mp : ∀ (c : ℕ) {X : CycleSum}, instanceSupport (cycle 2) (c • cycle 2) = {1, 2} →
      X ∈ solutions (cycle 2) (c • cycle 2) →
      X = X.coeff 1 • cycle 1 + X.coeff 2 • cycle 2 ∧ X.coeff 1 + 2 * X.coeff 2 = c := by
    intro c X hLc hX; have hXeq := eq_sum_coeff_smul_cycle
      (hLc ▸ support_subset_instanceSupport_of_mem_solutions h2ne hX)
    rw [Finset.sum_pair (by decide)] at hXeq; have hAX := (mem_solutions_iff h2ne).mp hX
    have hmul : cycle 2 * X = (X.coeff 1 + 2 * X.coeff 2) • cycle 2 := by
      nth_rw 1 [hXeq]; rw [left_distrib, mul_smul_comm, mul_smul_comm, hmul21, hmul22, smul_smul,
        ← add_smul]; congr 1; ring
    rw [hmul] at hAX; have hcf := congrArg (fun Y : CycleSum ↦ Y.coeff 2) hAX
    rw [coeff_nsmul, coeff_nsmul, coeff_cycle_self (by decide), mul_one, mul_one] at hcf
    exact ⟨hXeq, hcf⟩
  have hsol2 : solutions (cycle 2) (2 • cycle 2) = {2 • cycle 1, cycle 2} := by
    ext X; rw [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hX; obtain ⟨hXeq, _⟩ := hsol_mp 2 hL2 hX
      rcases (by omega : (X.coeff 1 = 2 ∧ X.coeff 2 = 0) ∨ (X.coeff 1 = 0 ∧ X.coeff 2 = 1))
          with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hXeq, h1, h2, zero_smul, add_zero]
      · right; rw [hXeq, h1, h2, zero_smul, zero_add, one_smul]
    · rintro (rfl | rfl) <;> rw [mem_solutions_iff h2ne]
      · rw [mul_smul_comm, hmul21]
      · exact hmul22
  have hsol4 : solutions (cycle 2) (4 • cycle 2) =
      {4 • cycle 1, 2 • cycle 1 + cycle 2, 2 • cycle 2} := by
    ext X; rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hX; obtain ⟨hXeq, _⟩ := hsol_mp 4 hL4 hX
      rcases (by omega : (X.coeff 1 = 4 ∧ X.coeff 2 = 0) ∨ (X.coeff 1 = 2 ∧ X.coeff 2 = 1) ∨
          (X.coeff 1 = 0 ∧ X.coeff 2 = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hXeq, h1, h2, zero_smul, add_zero]
      · right; left; rw [hXeq, h1, h2, one_smul]
      · right; right; rw [hXeq, h1, h2, zero_smul, zero_add]
    · rintro (rfl | rfl | rfl) <;> rw [mem_solutions_iff h2ne]
      · rw [mul_smul_comm, hmul21]
      · rw [left_distrib, mul_smul_comm, hmul21, hmul22, ← add_smul]
      · rw [mul_smul_comm, hmul22, smul_smul]; rfl
  have hsum : solutions (cycle 2) (4 • cycle 2) =
      sumScaleSolutions [(cycle 2, 2 • cycle 2, 1), (cycle 2, 2 • cycle 2, 1)] := by
    rw [sumScaleSolutions_cons, sumScaleSolutions_singleton, scaleCycleFinset_one, hsol2, hsol4]
    ext X; simp only [mem_addCycleFinset, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨2 • cycle 1, Or.inl rfl, 2 • cycle 1, Or.inl rfl, by rw [← add_smul]⟩
      · exact ⟨2 • cycle 1, Or.inl rfl, cycle 2, Or.inr rfl, rfl⟩
      · exact ⟨cycle 2, Or.inr rfl, cycle 2, Or.inr rfl, by rw [← two_nsmul]⟩
    · rintro ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩
      · left; rw [← add_smul]
      · right; left; rfl
      · right; left; rw [add_comm]
      · right; right; rw [← two_nsmul]
  have hdec : IsDecomposition (cycle 2) (4 • cycle 2)
      [(cycle 2, 2 • cycle 2, 1), (cycle 2, 2 • cycle 2, 1)] := by
    rw [isDecomposition_iff]; refine ⟨by simp, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, hsum⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨hcomp2, hc2, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact ⟨rfl, dvd_rfl⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_nsmul_eq,
        size_cycle]; decide
  have hcnt2 : solCount (cycle 2) (2 • cycle 2) = 2 := (solCount_def _ _).trans
    (hsol2 ▸ card_pair_ne_of_coeff 2 (by simp only [coeff_nsmul, coeff_cycle]; decide))
  have hcnt4 : solCount (cycle 2) (4 • cycle 2) = 3 := by
    rw [solCount_def, hsol4, Finset.card_insert_of_notMem,
      card_pair_ne_of_coeff 1 (by simp only [coeff_add, coeff_nsmul, coeff_cycle]; decide)]
    intro h; rcases Finset.mem_insert.mp h with h1 | h2
    · exact absurd (congrArg (fun Y : CycleSum ↦ Y.coeff 1) h1)
        (by simp only [coeff_add, coeff_nsmul, coeff_cycle]; decide)
    · exact absurd (congrArg (fun Y : CycleSum ↦ Y.coeff 1) (Finset.mem_singleton.mp h2))
        (by simp only [coeff_nsmul, coeff_cycle]; decide)
  refine ⟨⟨hdec, fun t ht ↦ ?_⟩, by rw [size_nsmul_eq, size_cycle]; decide, hcnt4,
    by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hcnt2]; rfl, by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hcnt2]; omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact hbasic2

/-- Erratum witness: `(C_6, 4 C_{12} + C_{18})` is consistent, compact, and non-basic, yet admits
no consistent split `(C_6, B₁), (C_6, B₂)` of any kind. -/
theorem not_exists_consistentSplit_four_cycle_twelve_add_eighteen :
    let A := cycle 6; let B := 4 • cycle 12 + cycle 18
    IsConsistent A B ∧ ¬ IsBasic A B ∧ IsCompact A B ∧
      ¬ ∃ B₁ B₂ : CycleSum, IsConsistentSplit A B B₁ B₂ := by
  dsimp only; have hsuppA : (cycle 6).support = {6} := support_cycle_pos (by decide)
  have hsuppB : (4 • cycle 12 + cycle 18).support = {12, 18} := by
    rw [support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; rfl
  have hL : instanceSupport (cycle 6) (4 • cycle 12 + cycle 18) = {4, 9} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 11
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; rfl) {12, 18} hsuppB]; decide
  have hcons : IsConsistent (cycle 6) (4 • cycle 12 + cycle 18) := by
    rw [isConsistent_iff, hL, hsuppA, hsuppB]; exact ⟨isInstance_of_size_pos (by simp [size_cycle])
      (by simp only [size.map_add, size_nsmul_eq, size_cycle]; decide), by decide⟩
  refine ⟨hcons, fun hb ↦ absurd (hsuppA ▸ (isBasic_iff.mp hb).2 12 (hsuppB ▸ by decide))
    (by decide), isCompact_iff.mpr ⟨(isConsistent_iff.mp hcons).1, by rw [hL]; decide⟩, ?_⟩
  rintro ⟨B₁, B₂, hcs⟩; obtain ⟨hsp, hc1, hc2⟩ := isConsistentSplit_iff.mp hcs
  have hBsum := (isSplit_iff.mp hsp).2.2
  have hsz_of_eq : ∀ U V : CycleSum, 4 • cycle 12 + cycle 18 = U + V →
      (∀ l, l ≠ 12 → l ≠ 18 → U.coeff l = 0) ∧ U.size = 12 * U.coeff 12 + 18 * U.coeff 18 := by
    intro U V hUV; have hU0 : ∀ l, l ≠ 12 → l ≠ 18 → U.coeff l = 0 := fun l hl12 hl18 ↦ by
      have hc := congrArg (fun Y : CycleSum ↦ Y.coeff l) hUV
      rw [coeff_add, coeff_add, coeff_nsmul, coeff_cycle_ne hl12, coeff_cycle_ne hl18,
        mul_zero, zero_add] at hc; omega
    have hUsup : U.support ⊆ {12, 18} := fun l hl ↦ by
      rw [mem_support_iff] at hl; rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot; have := hU0 l hnot.1 hnot.2; omega
    have hUeq := eq_sum_coeff_smul_cycle hUsup; rw [Finset.sum_pair (by decide)] at hUeq
    refine ⟨hU0, ?_⟩; nth_rw 1 [hUeq]
    rw [size.map_add, size_nsmul_eq, size_nsmul_eq, size_cycle, size_cycle]; ring
  have check_half : ∀ U V : CycleSum, IsConsistent (cycle 6) U → IsConsistent (cycle 6) V →
      4 • cycle 12 + cycle 18 = U + V → U.coeff 18 = 1 → False := by
    intro U V hcU hcV hUV hU18; obtain ⟨_, hszU⟩ := hsz_of_eq U V hUV
    obtain ⟨hV0, hszV⟩ := hsz_of_eq V U (add_comm U V ▸ hUV)
    have hc12 : U.coeff 12 + V.coeff 12 = 4 := by
      have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 12) hUV
      rw [coeff_add, coeff_add, coeff_nsmul, coeff_cycle_self (by decide),
        coeff_cycle_ne (by decide), mul_one, add_zero] at hc; exact hc.symm
    have hV18 : V.coeff 18 = 0 := by
      have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 18) hUV
      rw [coeff_add, coeff_add, coeff_nsmul, coeff_cycle_ne (by decide),
        coeff_cycle_self (by decide), mul_zero, zero_add] at hc; omega
    have h18_mem : 18 ∈ U.support := mem_support_iff.mpr (by omega)
    rw [← (isConsistent_iff.mp hcU).2, mem_lcmFinset] at h18_mem
    obtain ⟨_, ha, y, hy, hlcm18⟩ := h18_mem; rw [hsuppA, Finset.mem_singleton] at ha; subst ha
    have hy_le := le_instanceSize_of_mem_instanceSupport hy
    rw [instanceSize_def, size_cycle, hszU, hU18] at hy_le
    have hy_ge9 : 9 ≤ y := by
      by_contra hlt; have := pos_of_mem_instanceSupport hy
      rcases (by omega : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hlcm18 (by decide)
    obtain ⟨b, hb⟩ := nonempty_support_of_ne_zero (isInstance_iff.mp (isConsistent_iff.mp hcV).1).2
    have hb12 : b = 12 := by
      by_contra hne12; have := mem_support_iff.mp hb
      by_cases hb18 : b = 18
      · subst hb18; omega
      · have := hV0 b hne12 hb18; omega
    subst hb12; rw [← (isConsistent_iff.mp hcV).2, mem_lcmFinset] at hb
    obtain ⟨_, ha', x, hx, hlcm12⟩ := hb; rw [hsuppA, Finset.mem_singleton] at ha'; subst ha'
    have hx_le := le_instanceSize_of_mem_instanceSupport hx
    rw [instanceSize_def, size_cycle, hszV, hV18] at hx_le
    have hx_ge4 : 4 ≤ x := by
      by_contra hlt; have := pos_of_mem_instanceSupport hx
      rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl <;>
        exact absurd hlcm12 (by decide)
    omega
  have hc18 : B₁.coeff 18 + B₂.coeff 18 = 1 := by
    have hc := congrArg (fun Y : CycleSum ↦ Y.coeff 18) hBsum
    rw [coeff_add, coeff_add, coeff_nsmul, coeff_cycle_ne (by decide),
      coeff_cycle_self (by decide), mul_zero, zero_add] at hc; exact hc.symm
  rcases (by omega : B₁.coeff 18 = 1 ∨ B₂.coeff 18 = 1) with h1 | h2
  · exact check_half B₁ B₂ hc1 hc2 hBsum h1
  · exact check_half B₂ B₁ hc2 hc1 (add_comm B₁ B₂ ▸ hBsum) h2

private lemma list_split_of_mem {α : Type*} {x : α} {L : List α} (hx : x ∈ L) :
    ∃ L₁ L₂ : List α, L = L₁ ++ x :: L₂ := by
  induction L with
  | nil => exact absurd hx List.not_mem_nil
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact ⟨[], L, rfl⟩
    · obtain ⟨L₁, L₂, rfl⟩ := ih hxL; exact ⟨a :: L₁, L₂, rfl⟩

private lemma pairwise_replace_two {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α} {t t₁ t₂ : α}
    (hpw : (L₁ ++ t :: L₂).Pairwise R) (h12 : R t₁ t₂)
    (hleft : ∀ x, R t x → R t₁ x ∧ R t₂ x) (hright : ∀ x, R x t → R x t₁ ∧ R x t₂) :
    (L₁ ++ t₁ :: t₂ :: L₂).Pairwise R := by
  rw [List.pairwise_append] at hpw ⊢; obtain ⟨hL1, htL2, hcross⟩ := hpw
  rw [List.pairwise_cons] at htL2; obtain ⟨ht_L2, hL2⟩ := htL2
  refine ⟨hL1, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_,
      List.pairwise_cons.mpr ⟨fun b hb ↦ (hleft b (ht_L2 b hb)).2, hL2⟩⟩, fun a ha b hb ↦ ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hbL2
    · exact h12
    · exact (hleft b (ht_L2 b hbL2)).1
  · have ha_t : R a t := hcross a ha t List.mem_cons_self
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hright a ha_t).1
    · rcases List.mem_cons.mp hb' with rfl | hbL2
      · exact (hright a ha_t).2
      · exact hcross a ha b (List.mem_cons_of_mem t hbL2)

private lemma reduceInstance_scaledSupport {A B : CycleSum} (hc : IsConsistent A B) :
    scaleFinset (finsetGcd (instanceSupport A B))
      (instanceSupport (reduceInstance A B).1 (reduceInstance A B).2) = instanceSupport A B := by
  rw [(reduceInstance_spec hc).2.2.2.1,
    scaleFinset_divFinset (dvdAll_iff_dvd_finsetGcd.mpr dvd_rfl)]

private lemma decomposition_step_or_empty_with_inv {A B : CycleSum} {P : CycleSum → Prop}
    (hP_split : ∀ C p v, P C → P (filterByPadicVal C p v) ∧ P (C - filterByPadicVal C p v))
    (hP_div : ∀ C d, P C → P (cycleDiv C d)) {L : List (CycleSum × CycleSum × ℕ)}
    (hd : IsDisjointDecomposition A B L) (hPL : ∀ s ∈ L, P s.2.1)
    (hnb : ¬ IsBasicDecomposition A B L) :
    solutions A B = ∅ ∨ ∃ L' : List (CycleSum × CycleSum × ℕ),
      IsDisjointDecomposition A B L' ∧ (∀ s ∈ L', P s.2.1) ∧ L'.length = L.length + 1 := by
  obtain ⟨hdec, hpw⟩ := isDisjointDecomposition_iff.mp hd
  obtain ⟨_, htriples, hA_props, hBsum_le, hsol_eq⟩ := isDecomposition_iff.mp hdec
  rw [isBasicDecomposition_iff] at hnb; push Not at hnb
  obtain ⟨t, htL, ht_nb⟩ := hnb hdec; obtain ⟨ht_comp, ht_cons, ht_p⟩ := htriples t htL
  obtain ⟨ht_Asz, ht_Alcm⟩ := hA_props t htL
  obtain ⟨b, _, p, _, _, hs, hperf, _, hdisjL, hunion_sub, _⟩ :=
    exists_perfect_split_of_not_isBasic_of_isCompact ht_cons ht_nb ht_comp
  let B₁ := filterByPadicVal t.2.1 p (padicValNat p b); let B₂ := t.2.1 - B₁
  obtain ⟨hPB1, hPB2⟩ := hP_split t.2.1 p (padicValNat p b) (hPL t htL)
  change IsSplit t.1 t.2.1 B₁ B₂ at hs; change IsPerfectSplit t.1 t.2.1 B₁ B₂ at hperf
  change Disjoint (instanceSupport t.1 B₁) (instanceSupport t.1 B₂) at hdisjL
  change instanceSupport t.1 B₁ ∪ instanceSupport t.1 B₂ ⊆ instanceSupport t.1 t.2.1 at hunion_sub
  by_cases hcons12 : IsConsistent t.1 B₁ ∧ IsConsistent t.1 B₂
  · right; obtain ⟨hc1, hc2⟩ := hcons12
    obtain ⟨hq1_pos, hc1', hcomp1', _, hsol1', _, hAsz1', hlcm1', hBsz1'⟩ := reduceInstance_spec hc1
    obtain ⟨hq2_pos, hc2', hcomp2', _, hsol2', _, hAsz2', hlcm2', hBsz2'⟩ := reduceInstance_spec hc2
    let t₁ : CycleSum × CycleSum × ℕ := ((reduceInstance t.1 B₁).1, (reduceInstance t.1 B₁).2,
      t.2.2 * finsetGcd (instanceSupport t.1 B₁))
    let t₂ : CycleSum × CycleSum × ℕ := ((reduceInstance t.1 B₂).1, (reduceInstance t.1 B₂).2,
      t.2.2 * finsetGcd (instanceSupport t.1 B₂))
    obtain ⟨L₁, L₂, rfl⟩ := list_split_of_mem htL; let L' := L₁ ++ t₁ :: t₂ :: L₂
    have hPL' : ∀ s ∈ L', P s.2.1 := fun s hsL' ↦ by
      dsimp only [L'] at hsL'; rw [List.mem_append, List.mem_cons, List.mem_cons] at hsL'
      rcases hsL' with hsL1 | rfl | rfl | hsL2
      · exact hPL s (List.mem_append_left _ hsL1)
      · exact hP_div B₁ _ hPB1
      · exact hP_div B₂ _ hPB2
      · exact hPL s (List.mem_append_right _ (List.mem_cons_of_mem t hsL2))
    refine ⟨L', ?_, hPL', by simp [L', List.length_append, List.length_cons]; omega⟩
    have hS1_eq : scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1) =
        scaleFinset t.2.2 (instanceSupport t.1 B₁) := by
      dsimp only [t₁]; rw [← scaleFinset_mul, reduceInstance_scaledSupport hc1]
    have hS2_eq : scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1) =
        scaleFinset t.2.2 (instanceSupport t.1 B₂) := by
      dsimp only [t₂]; rw [← scaleFinset_mul, reduceInstance_scaledSupport hc2]
    have hsol_t : scaleCycleFinset (solutions t.1 t.2.1) t.2.2 =
        addCycleFinset (scaleCycleFinset (solutions t₁.1 t₁.2.1) t₁.2.2)
          (scaleCycleFinset (solutions t₂.1 t₂.2.1) t₂.2.2) := by
      dsimp only [t₁, t₂]; rw [(isPerfectSplit_iff.mp hperf).2]
      change scaleCycleFinset (addCycleFinset (solutions t.1 B₁) (solutions t.1 B₂)) t.2.2 = _
      rw [scaleCycleFinset_addCycleFinset, hsol1', hsol2',
        scaleCycleFinset_scaleCycleFinset, scaleCycleFinset_scaleCycleFinset]
    have hB_eq : B₁.size + B₂.size = t.2.1.size := by
      rw [← size.map_add, ← (isSplit_iff.mp hs).2.2]
    have hdec' : IsDecomposition A B L' := by
      rw [isDecomposition_iff]; refine ⟨?_, fun s hsL' ↦ ?_, fun s hsL' ↦ ?_, ?_, ?_⟩
      · dsimp only [L']; intro hnil
        cases L₁ with | nil => simp at hnil | cons _ _ => simp at hnil
      · dsimp only [L'] at hsL'; rw [List.mem_append, List.mem_cons, List.mem_cons] at hsL'
        rcases hsL' with hsL1 | rfl | rfl | hsL2
        · exact htriples s (List.mem_append_left _ hsL1)
        · exact ⟨hcomp1', hc1', Nat.mul_pos ht_p hq1_pos⟩
        · exact ⟨hcomp2', hc2', Nat.mul_pos ht_p hq2_pos⟩
        · exact htriples s (List.mem_append_right _ (List.mem_cons_of_mem t hsL2))
      · dsimp only [L'] at hsL'; rw [List.mem_append, List.mem_cons, List.mem_cons] at hsL'
        rcases hsL' with hsL1 | rfl | rfl | hsL2
        · exact hA_props s (List.mem_append_left _ hsL1)
        · exact ⟨hAsz1'.trans ht_Asz, dvd_trans hlcm1' ht_Alcm⟩
        · exact ⟨hAsz2'.trans ht_Asz, dvd_trans hlcm2' ht_Alcm⟩
        · exact hA_props s (List.mem_append_right _ (List.mem_cons_of_mem t hsL2))
      · have hsum_le : (L'.map (fun s ↦ s.2.1.size)).sum ≤
            ((L₁ ++ t :: L₂).map (fun s ↦ s.2.1.size)).sum := by
          dsimp only [L']
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          change _ + ((reduceInstance t.1 B₁).2.size + ((reduceInstance t.1 B₂).2.size + _)) ≤ _
          omega
        exact hsum_le.trans hBsum_le
      · rw [hsol_eq]; dsimp only [L']
        rw [sumScaleSolutions_append, sumScaleSolutions_append, sumScaleSolutions_cons,
          sumScaleSolutions_cons, sumScaleSolutions_cons, hsol_t, addCycleFinset_assoc]
    have hS1_sub := hS1_eq ▸ scaleFinset_mono (hunion_sub.trans' Finset.subset_union_left)
    have hS2_sub := hS2_eq ▸ scaleFinset_mono (hunion_sub.trans' Finset.subset_union_right)
    exact isDisjointDecomposition_iff.mpr ⟨hdec',
      pairwise_replace_two hpw (hS1_eq ▸ hS2_eq ▸ disjoint_scaleFinset ht_p hdisjL)
        (fun x hx ↦ ⟨Disjoint.mono_left hS1_sub hx, Disjoint.mono_left hS2_sub hx⟩)
        (fun x hx ↦ ⟨Disjoint.mono_right hS1_sub hx, Disjoint.mono_right hS2_sub hx⟩)⟩
  · left; rw [not_and_or] at hcons12; have ht_empty : solutions t.1 t.2.1 = ∅ := by
      rw [(isPerfectSplit_iff.mp hperf).2]
      change addCycleFinset (solutions t.1 B₁) (solutions t.1 B₂) = ∅; rw [addCycleFinset_empty_iff]
      rcases hcons12 with hnc1 | hnc2
      · exact Or.inl (solutions_eq_empty_of_not_isConsistent (isSplit_iff.mp hs).1 hnc1)
      · exact Or.inr (solutions_eq_empty_of_not_isConsistent (isSplit_iff.mp hs).2.1 hnc2)
    rw [hsol_eq]; exact sumScaleSolutions_eq_empty_of_mem htL ht_empty

/-- Unconditional decomposition step (repaired `\label{lem:decomposition}`): given a non-basic
disjoint decomposition `L` of `(A, B)` of length `k`, either `solutions A B = ∅` or there exists
a disjoint decomposition `L'` of `(A, B)` of length `k + 1`. -/
theorem decomposition_step_or_empty {A B : CycleSum} {L : List (CycleSum × CycleSum × ℕ)}
    (hd : IsDisjointDecomposition A B L) (hnb : ¬ IsBasicDecomposition A B L) :
    solutions A B = ∅ ∨ ∃ L' : List (CycleSum × CycleSum × ℕ),
      IsDisjointDecomposition A B L' ∧ L'.length = L.length + 1 := by
  rcases decomposition_step_or_empty_with_inv (P := fun _ ↦ True)
      (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ _ ↦ trivial) hd (fun _ _ ↦ trivial) hnb with
    hempty | ⟨L', hd', _, hlen⟩
  · exact Or.inl hempty
  · exact Or.inr ⟨L', hd', hlen⟩

/-- Repaired `\label{lem:decomposition}` under $A \mid B$: given a consistent instance $(A, B)$
with $A \mid B$ and a non-basic disjoint decomposition `L` of length `k`, there exists a disjoint
decomposition `L'` of length `k + 1`. -/
theorem decomposition_succ_of_not_isBasic_of_dvd {A B : CycleSum}
    (hc : IsConsistent A B) (hdvd : A ∣ B) {L : List (CycleSum × CycleSum × ℕ)}
    (hd : IsDisjointDecomposition A B L) (hnb : ¬ IsBasicDecomposition A B L) :
    ∃ L' : List (CycleSum × CycleSum × ℕ),
      IsDisjointDecomposition A B L' ∧ L'.length = L.length + 1 := by
  have hne := (dvd_iff_solutions_nonempty (isInstance_iff.mp (isConsistent_iff.mp hc).1).1).mp hdvd
  rcases decomposition_step_or_empty hd hnb with hempty | hsucc
  · rw [hempty] at hne; exact absurd hne Finset.not_nonempty_empty
  · exact hsucc

private lemma length_le_size_of_isDecomposition {A B : CycleSum}
    {L : List (CycleSum × CycleSum × ℕ)} (hd : IsDecomposition A B L) : L.length ≤ B.size := by
  obtain ⟨_, htriples, _, hBsum, _⟩ := isDecomposition_iff.mp hd
  have hsum : ∀ M : List (CycleSum × CycleSum × ℕ),
      (∀ t ∈ M, 0 < t.2.1.size) → M.length ≤ (M.map (fun t ↦ t.2.1.size)).sum := by
    intro M; induction M with
    | nil => simp
    | cons t M ih =>
      intro h; have := h t List.mem_cons_self; have := ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  refine (hsum L fun t ht ↦ Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp
    (isInstance_iff.mp (isConsistent_iff.mp (htriples t ht).2.1).1).2)).trans hBsum

private lemma exists_basic_disjointDecomposition_or_empty_with_inv {A B : CycleSum}
    {P : CycleSum → Prop}
    (hP_split : ∀ C p v, P C → P (filterByPadicVal C p v) ∧ P (C - filterByPadicVal C p v))
    (hP_div : ∀ C d, P C → P (cycleDiv C d)) (hc : IsConsistent A B) (hPB : P B) :
    solutions A B = ∅ ∨ ∃ L : List (CycleSum × CycleSum × ℕ),
      IsDisjointDecomposition A B L ∧ IsBasicDecomposition A B L ∧ (∀ s ∈ L, P s.2.1) ∧
        L.length ≤ B.size ∧ solCount A B = (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  have hloop : ∀ n : ℕ, ∀ L : List (CycleSum × CycleSum × ℕ),
      B.size - L.length = n → IsDisjointDecomposition A B L → (∀ s ∈ L, P s.2.1) →
        solutions A B = ∅ ∨ ∃ L' : List (CycleSum × CycleSum × ℕ),
          IsDisjointDecomposition A B L' ∧ IsBasicDecomposition A B L' ∧ (∀ s ∈ L', P s.2.1) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L hn hd hPL; by_cases hb : IsBasicDecomposition A B L
      · exact Or.inr ⟨L, hd, hb, hPL⟩
      · rcases decomposition_step_or_empty_with_inv hP_split hP_div hd hPL hb with
          hempty | ⟨L', hd', hPL', _⟩
        · exact Or.inl hempty
        · have := length_le_size_of_isDecomposition hd'.1
          have := length_le_size_of_isDecomposition hd.1
          exact ih (B.size - L'.length) (by omega) L' rfl hd' hPL'
  obtain ⟨hd_pos, hc', hcomp', _, hsol', _, hAsz', hlcm', hBsz'⟩ := reduceInstance_spec hc
  let L₀ := [((reduceInstance A B).1, (reduceInstance A B).2, finsetGcd (instanceSupport A B))]
  have hdec0 : IsDisjointDecomposition A B L₀ := by
    refine isDisjointDecomposition_iff.mpr ⟨isDecomposition_iff.mpr ?_, List.pairwise_singleton _ _⟩
    refine ⟨by simp [L₀], fun t ht ↦ ?_, fun t ht ↦ ?_, by simp [L₀, hBsz'],
      by simp only [L₀, sumScaleSolutions_singleton, hsol']⟩
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨hcomp', hc', hd_pos⟩
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨hAsz', hlcm'⟩
  have hPL0 : ∀ s ∈ L₀, P s.2.1 := fun s hs ↦ by
    rw [List.mem_singleton] at hs; subst hs; exact hP_div B _ hPB
  rcases hloop (B.size - L₀.length) L₀ rfl hdec0 hPL0 with hempty | ⟨L, hd, hb, hPL⟩
  · exact Or.inl hempty
  · exact Or.inr ⟨L, hd, hb, hPL, length_le_size_of_isDecomposition hd.1,
      solCount_eq_prod_of_isDisjointDecomposition hd⟩

private lemma exists_basic_disjointDecomposition_or_empty {A B : CycleSum} (hc : IsConsistent A B) :
    solutions A B = ∅ ∨ ∃ L : List (CycleSum × CycleSum × ℕ),
      IsDisjointDecomposition A B L ∧ IsBasicDecomposition A B L ∧ L.length ≤ B.size ∧
        solCount A B = (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  rcases exists_basic_disjointDecomposition_or_empty_with_inv (P := fun _ ↦ True)
      (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) (fun _ _ _ ↦ trivial) hc trivial with
    hempty | ⟨L, hd, hb, _, hlen, hcnt⟩
  · exact Or.inl hempty
  · exact Or.inr ⟨L, hd, hb, hlen, hcnt⟩

/-- Repaired `\label{lem:decompo2}` under $A \mid B$: every consistent instance $(A, B)$ with
$A \mid B$ admits a basic disjoint decomposition `L` of length at most `|B|`, with
`solCount A B = ∏ solCount A_i B_i`. -/
theorem exists_basic_disjointDecomposition_of_dvd {A B : CycleSum} (hc : IsConsistent A B)
    (hdvd : A ∣ B) : ∃ L : List (CycleSum × CycleSum × ℕ),
      IsDisjointDecomposition A B L ∧ IsBasicDecomposition A B L ∧ L.length ≤ B.size ∧
        solCount A B = (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  have hne := (dvd_iff_solutions_nonempty (isInstance_iff.mp (isConsistent_iff.mp hc).1).1).mp hdvd
  rcases exists_basic_disjointDecomposition_or_empty hc with hempty | ⟨L, hres⟩
  · rw [hempty] at hne; exact absurd hne Finset.not_nonempty_empty
  · exact ⟨L, hres⟩

/-- Repaired Lemma 2: for every consistent instance $(A, B)$, there exists a
nonempty list `L` of length `≤ |B|` of basic instances `(A_i, B_i)` and positive multipliers `p_i`
satisfying all four bullets of `\label{lem:main}`, pairwise disjointness of `p_i L(A_i, B_i)`, and
`solCount A B = ∏ solCount A_i B_i` (taking `[(A, C_1, 1)]` when `sol(A, B) = ∅`). -/
theorem exists_lemma2_basic_list {A B : CycleSum} (hc : IsConsistent A B) :
    ∃ L : List (CycleSum × CycleSum × ℕ),
      L ≠ [] ∧ L.length ≤ B.size ∧ (∀ t ∈ L, IsBasic t.1 t.2.1 ∧ 0 < t.2.2) ∧
      (∀ t ∈ L, t.1.size = A.size ∧ finsetLcm t.1.support ∣ finsetLcm A.support) ∧
      (L.map (fun t ↦ t.2.1.size)).sum ≤ B.size ∧ solutions A B = sumScaleSolutions L ∧
      L.Pairwise (fun t₁ t₂ ↦ Disjoint (scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1))
        (scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1))) ∧
      solCount A B = (L.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  rcases exists_basic_disjointDecomposition_or_empty hc with hempty | ⟨L, hd, hb, hlen, hcnt⟩
  · have hA : A ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).1
    have hBpos : 1 ≤ B.size := pos_of_isConsistent_right hc
    have hA_ne1 : A ≠ 1 := fun h1 ↦ (dvd_iff_solutions_nonempty hA).not.mpr
      (by rw [hempty]; exact Finset.not_nonempty_empty) ⟨B, by rw [h1, one_mul]⟩
    have hsol1 : solutions A (cycle 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
      have := (size_eq_div_of_mem_solutions hA hX).2; rw [size_cycle] at this
      exact hA_ne1 (size_eq_one_iff.mp (Nat.dvd_one.mp this))
    have hbasic1 : IsBasic A (cycle 1) := isBasic_iff.mpr
      ⟨isInstance_iff.mpr ⟨hA, cycle_ne_zero (by decide)⟩, fun b hb ↦ by
        rw [support_cycle_pos (by decide), Finset.mem_singleton] at hb; subst hb; exact one_dvd _⟩
    refine ⟨[(A, cycle 1, 1)], by simp, by simp [hBpos], fun t ht ↦ ?_, fun t ht ↦ ?_,
      by simp [size_cycle, hBpos],
      by rw [sumScaleSolutions_singleton, scaleCycleFinset_one, hsol1, hempty],
      List.pairwise_singleton _ _, by simp [solCount_def, hempty, hsol1]⟩
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨hbasic1, Nat.zero_lt_one⟩
    · rw [List.mem_singleton] at ht; subst ht; exact ⟨rfl, dvd_rfl⟩
  · obtain ⟨hdec, hpw⟩ := isDisjointDecomposition_iff.mp hd
    obtain ⟨hne, htriples, hAprops, hBsum, hsol⟩ := isDecomposition_iff.mp hdec
    exact ⟨L, hne, hlen, fun t ht ↦ ⟨(isBasicDecomposition_iff.mp hb).2 t ht, (htriples t ht).2.2⟩,
      hAprops, hBsum, hsol, hpw, hcnt⟩

/-- Source example (`lines 1029-1043`): `[(2 C_3, 8 C_3, 4), (C_6, 3 C_6, 1)]` is a basic
disjoint decomposition of `(C_6, 3 C_6 + 8 C_{12})` with `solCount = 6`. -/
theorem decomposition_example :
    let A := cycle 6; let B := 3 • cycle 6 + 8 • cycle 12
    let L : List (CycleSum × CycleSum × ℕ) :=
      [(2 • cycle 3, 8 • cycle 3, 4), (cycle 6, 3 • cycle 6, 1)]
    IsBasicDecomposition A B L ∧ IsDisjointDecomposition A B L ∧ solCount A B = 6 := by
  dsimp only; obtain ⟨hcs, hperf, _, _, hcnt⟩ := split_example_spec
  obtain ⟨_, hc1, hc2⟩ := isConsistentSplit_iff.mp hcs
  obtain ⟨hred, _, _⟩ := reduceInstance_example
  obtain ⟨_, hc1', hcomp1', _, hsol1', _, hAsz1', hlcm1', _⟩ := reduceInstance_spec hc1
  rw [hred] at hc1' hcomp1' hsol1' hAsz1' hlcm1'
  have hL8 : instanceSupport (cycle 6) (8 • cycle 12) = {4, 12} := by
    rw [instanceSupport_cycle_eq_filter 6 (by decide) _ 16
      (by simp only [size_nsmul_eq, size_cycle]) {12}
      (by rw [support_nsmul_pos (by decide), support_cycle_pos (by decide)])]; decide
  have hgcd : finsetGcd (instanceSupport (cycle 6) (8 • cycle 12)) = 4 := by rw [hL8]; decide
  rw [hgcd] at hsol1'; have hL2 := not_mem_instanceSupport_split_example_six.1
  have hcomp2 : IsCompact (cycle 6) (3 • cycle 6) :=
    isCompact_iff.mpr ⟨(isConsistent_iff.mp hc2).1, by rw [hL2]; decide⟩
  have hbasic1 :=
    isBasic_smul_cycle_same (c := 2) (d := 8) (l := 3) (by decide) (by decide) (by decide)
  have hbasic2 : IsBasic (cycle 6) (3 • cycle 6) := by
    simpa only [one_smul] using isBasic_smul_cycle_same (c := 1) (d := 3) (l := 6)
      (by decide) (by decide) (by decide)
  have hsum : solutions (cycle 6) (3 • cycle 6 + 8 • cycle 12) =
      sumScaleSolutions [(2 • cycle 3, 8 • cycle 3, 4), (cycle 6, 3 • cycle 6, 1)] := by
    rw [(isPerfectSplit_iff.mp hperf).2, sumScaleSolutions_cons, sumScaleSolutions_singleton,
      hsol1', scaleCycleFinset_one]; rfl
  have hdec : IsDecomposition (cycle 6) (3 • cycle 6 + 8 • cycle 12)
      [(2 • cycle 3, 8 • cycle 3, 4), (cycle 6, 3 • cycle 6, 1)] := by
    rw [isDecomposition_iff]; refine ⟨by simp, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, hsum⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨hcomp1', hc1', by decide⟩
      · exact ⟨hcomp2, hc2, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨hAsz1', hlcm1'⟩
      · exact ⟨rfl, dvd_rfl⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size.map_add,
        size_nsmul_eq, size_cycle]; decide
  have hL1' : instanceSupport (2 • cycle 3) (8 • cycle 3) = {1, 3} := by
    have hspec := reduceInstance_spec hc1; rw [hred, hgcd] at hspec; rw [hspec.2.2.2.1, hL8]; decide
  have hpw : ([(2 • cycle 3, 8 • cycle 3, 4), (cycle 6, 3 • cycle 6, 1)] :
      List (CycleSum × CycleSum × ℕ)).Pairwise (fun t₁ t₂ ↦
        Disjoint (scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1))
          (scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1))) := by
    rw [List.pairwise_cons]; refine ⟨fun t ht ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at ht; subst ht; rw [hL1', hL2]; decide
  refine ⟨⟨hdec, fun t ht ↦ ?_⟩, isDisjointDecomposition_iff.mpr ⟨hdec, hpw⟩, hcnt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl
  · exact hbasic1
  · exact hbasic2

/-! ### Section 5: Principal Support Theory -/

/-- Principal support $L'(A, B) = L(A, B) \setminus L(B)$ of an instance $(A, B)$. -/
noncomputable def principalSupport (A B : CycleSum) : Finset ℕ := instanceSupport A B \ B.support

/-- Explicit definition of `principalSupport A B`. -/
theorem principalSupport_def (A B : CycleSum) :
    principalSupport A B = instanceSupport A B \ B.support := rfl

/-- Membership in `principalSupport A B`. -/
@[simp] theorem mem_principalSupport {A B : CycleSum} {x : ℕ} :
    x ∈ principalSupport A B ↔ x ∈ instanceSupport A B ∧ x ∉ B.support := Finset.mem_sdiff

private lemma mul_le_mul_left_cycleSum {A U V : CycleSum} (h : U ≤ V) : A * U ≤ A * V := by
  rw [← add_tsub_cancel_of_le h, left_distrib, le_iff_coeff]; intro l
  rw [coeff_add]; exact Nat.le_add_right _ _

private lemma mul_tsub_eq_tsub_mul {A U V : CycleSum} (h : U ≤ V) :
    A * (V - U) = A * V - A * U := by
  apply ext_coeff_all; intro l
  have hc : (A * U).coeff l + (A * (V - U)).coeff l = (A * V).coeff l := by
    rw [← coeff_add, ← left_distrib, add_tsub_cancel_of_le h]
  rw [coeff_tsub]; omega

private lemma cycle_le_of_mem_support {X : CycleSum} {b : ℕ} (hb : b ∈ X.support) :
    cycle b ≤ X := by
  rw [← one_smul ℕ (cycle b)]; exact nsmul_cycle_le_of_le_coeff (mem_support_iff.mp hb)

/-- Inductive greedy-step invariant (`\label{lem:principal_support}`, `line 1078`): if
`A * (Y - Yᵢ) = Bᵢ` with `Bᵢ ≠ 0`, `Y.support ⊆ B.support`, and `A ∣ B`, then letting
`b = min L(Bᵢ)`, we have `b ∈ L(Y - Yᵢ)` and `A * C_b ≤ Bᵢ`. -/
theorem exists_min_cycle_le_of_mul_eq {A B Y Yᵢ Bᵢ : CycleSum}
    (hBi : Bᵢ ≠ 0) (hY : Y.support ⊆ B.support) (hdvd : A ∣ B) (hmul : A * (Y - Yᵢ) = Bᵢ) :
    let b := Bᵢ.support.min' (nonempty_support_of_ne_zero hBi)
    b ∈ (Y - Yᵢ).support ∧ A * cycle b ≤ Bᵢ := by
  intro b; have hb_mem : b ∈ Bᵢ.support := Finset.min'_mem _ _
  have hb_mul : b ∈ lcmFinset A.support (Y - Yᵢ).support := by rwa [← support_mul, hmul]
  obtain ⟨a₀, _, y, hy, hlcm⟩ := mem_lcmFinset.mp hb_mul
  have hy_B : y ∈ B.support := hY (support_tsub_subset Yᵢ Y hy)
  obtain ⟨S, hBS⟩ := hdvd; rw [hBS, support_mul, mem_lcmFinset] at hy_B
  obtain ⟨a, ha, _, _, hay⟩ := hy_B; have hy_Bi : y ∈ Bᵢ.support := by
    rw [← hmul, support_mul, mem_lcmFinset]
    exact ⟨a, ha, y, hy, Nat.lcm_eq_right (hay ▸ Nat.dvd_lcm_left a _)⟩
  have hyb : y = b := le_antisymm
    (Nat.le_of_dvd (pos_of_mem_support hb_mem) (hlcm ▸ Nat.dvd_lcm_right a₀ y))
    (Finset.min'_le _ y hy_Bi)
  subst hyb; exact ⟨hy, hmul ▸ mul_le_mul_left_cycleSum (cycle_le_of_mem_support hy)⟩

private lemma unique_mul_eq_of_support_subset :
    ∀ n : ℕ, ∀ {A B B₀ Y₁ Y₂ : CycleSum},
      A ≠ 0 → B₀.size = n → A ∣ B → Y₁.support ⊆ B.support → Y₂.support ⊆ B.support →
        A * Y₁ = B₀ → A * Y₂ = B₀ → Y₁ = Y₂ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B B₀ Y₁ Y₂ hA hn hdvd hY₁ hY₂ hm1 hm2; by_cases hB₀ : B₀ = 0
    · subst hB₀; exact ((eq_zero_or_eq_zero_of_mul_eq_zero hm1).resolve_left hA).trans
        ((eq_zero_or_eq_zero_of_mul_eq_zero hm2).resolve_left hA).symm
    · let b := B₀.support.min' (nonempty_support_of_ne_zero hB₀)
      have hB₀_pos : 0 < n := hn ▸ Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hB₀)
      have hmin1 := exists_min_cycle_le_of_mul_eq hB₀ hY₁ hdvd (by rw [tsub_zero]; exact hm1)
      have hmin2 := exists_min_cycle_le_of_mul_eq hB₀ hY₂ hdvd (by rw [tsub_zero]; exact hm2)
      have hcb1 := cycle_le_of_mem_support (by simpa only [tsub_zero] using hmin1.1)
      have hcb2 := cycle_le_of_mem_support (by simpa only [tsub_zero] using hmin2.1)
      have hAb : A * cycle b ≤ B₀ := hmin1.2; have hAcb_pos : 0 < (A * cycle b).size := by
        rw [size.map_mul, size_cycle]
        exact mul_pos (Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA))
          (pos_of_mem_support (Finset.min'_mem _ _))
      have hsub := ih (B₀ - A * cycle b).size (by rw [size_tsub hAb, hn]; omega)
        hA rfl hdvd (fun l hl ↦ hY₁ (support_tsub_subset (cycle b) Y₁ hl))
        (fun l hl ↦ hY₂ (support_tsub_subset (cycle b) Y₂ hl))
        (by rw [mul_tsub_eq_tsub_mul hcb1, hm1]) (by rw [mul_tsub_eq_tsub_mul hcb2, hm2])
      rw [← add_tsub_cancel_of_le hcb1, ← add_tsub_cancel_of_le hcb2, hsub]

/-- Generalized uniqueness of extension: for `A ≠ 0` and any
`X`, there is at most one `Y` with `L(Y) ⊆ L(B)` such that `A * (X + Y) = B`. -/
theorem unique_extension_of_support_subset {A B X Y₁ Y₂ : CycleSum}
    (hA : A ≠ 0) (hY₁ : Y₁.support ⊆ B.support) (hY₂ : Y₂.support ⊆ B.support)
    (h1 : A * (X + Y₁) = B) (h2 : A * (X + Y₂) = B) : Y₁ = Y₂ := by
  have hmul : A * Y₁ = A * Y₂ :=
    add_left_cancel (a := A * X) (by rw [← left_distrib, ← left_distrib, h1, h2])
  exact unique_mul_eq_of_support_subset (A * Y₁).size hA rfl ⟨X + Y₁, h1.symm⟩ hY₁ hY₂ rfl hmul.symm

/-- Uniqueness of extension from the principal support: for
`A ≠ 0`, `L(X) ⊆ L'(A, B)`, and `L(Y₁), L(Y₂) ⊆ L(B)`, `A * (X + Y₁) = B` and
`A * (X + Y₂) = B` imply `Y₁ = Y₂` and `Disjoint X.support Y₁.support`. -/
theorem unique_extension_of_support_subset_principalSupport {A B X Y₁ Y₂ : CycleSum}
    (hA : A ≠ 0) (hX : X.support ⊆ principalSupport A B)
    (hY₁ : Y₁.support ⊆ B.support) (hY₂ : Y₂.support ⊆ B.support)
    (h1 : A * (X + Y₁) = B) (h2 : A * (X + Y₂) = B) : Y₁ = Y₂ ∧ Disjoint X.support Y₁.support :=
  ⟨unique_extension_of_support_subset hA hY₁ hY₂ h1 h2,
    Finset.disjoint_left.mpr fun _ hlX hlY ↦ (mem_principalSupport.mp (hX hlX)).2 (hY₁ hlY)⟩

private noncomputable def filterSupport (X : CycleSum) (S : Finset ℕ) : CycleSum :=
  ⟨X.toFinsupp.filter fun q : ℕ+ ↦ (q : ℕ) ∈ S⟩

private lemma coeff_filterSupport (X : CycleSum) (S : Finset ℕ) (l : ℕ) :
    (filterSupport X S).coeff l = if l ∈ S then X.coeff l else 0 := by
  by_cases hl : 0 < l
  · rw [coeff_def, filterSupport]; simp only [hl, ↓reduceDIte, Finsupp.filter_apply]
    change (if l ∈ S then X.toFinsupp (Nat.toPNat l hl) else 0) = _; rw [← coeff_pnat]; rfl
  · simp [Nat.eq_zero_of_not_pos hl]

private lemma filterSupport_add_of_sdiff {X : CycleSum} {I J : Finset ℕ} (hX : X.support ⊆ I) :
    filterSupport X (I \ J) + filterSupport X J = X := by
  apply ext_coeff_all; intro l; rw [coeff_add, coeff_filterSupport, coeff_filterSupport]
  by_cases hlJ : l ∈ J; · simp [Finset.mem_sdiff, hlJ]
  · by_cases hlI : l ∈ I; · simp [Finset.mem_sdiff, hlI, hlJ]
    · simp [Finset.mem_sdiff, hlI, hlJ, coeff_eq_zero_of_notMem_support fun h ↦ hlI (hX h)]

/-- Solutions are uniquely determined by their multiplicities on `principalSupport A B`
(`line 1056`). -/
theorem eq_of_eq_on_principalSupport_of_mem_solutions {A B X X' : CycleSum}
    (hA : A ≠ 0) (hX : X ∈ solutions A B) (hX' : X' ∈ solutions A B)
    (heq : ∀ x ∈ principalSupport A B, X.coeff x = X'.coeff x) : X = X' := by
  let X₀ := filterSupport X (principalSupport A B); let Y₁ := filterSupport X B.support
  let X₀' := filterSupport X' (principalSupport A B); let Y₂ := filterSupport X' B.support
  have hX_split : X₀ + Y₁ = X :=
    filterSupport_add_of_sdiff (support_subset_instanceSupport_of_mem_solutions hA hX)
  have hX'_split : X₀' + Y₂ = X' :=
    filterSupport_add_of_sdiff (support_subset_instanceSupport_of_mem_solutions hA hX')
  have hX₀_eq : X₀ = X₀' := by
    apply ext_coeff_all; intro l; rw [coeff_filterSupport, coeff_filterSupport]
    split_ifs with hl
    · exact heq l hl
    · rfl
  have hsub : ∀ Z : CycleSum, (filterSupport Z B.support).support ⊆ B.support := fun Z l hl ↦ by
    rw [mem_support_iff, coeff_filterSupport] at hl
    split_ifs at hl with h
    · exact h
    · omega
  have hY₁_eq : Y₁ = Y₂ := unique_extension_of_support_subset hA (hsub X) (hsub X')
    (by rw [hX_split, (mem_solutions_iff hA).mp hX])
    (by rw [hX₀_eq, hX'_split, (mem_solutions_iff hA).mp hX'])
  rw [← hX_split, ← hX'_split, hX₀_eq, hY₁_eq]

/-- Principal support characterization (Lemma 12, `lines 1105-1114`): for any consistent
instance `(A, B)`, `L'(A, B) = L(A, B) \ Mult(L(B))`. -/
theorem principalSupport_eq_filter_not_mem_multiplesSet {A B : CycleSum} (hc : IsConsistent A B) :
    principalSupport A B = @Finset.filter _ (· ∉ multiplesSet B.support) (Classical.decPred _)
      (instanceSupport A B) := by
  ext x; rw [mem_principalSupport, @Finset.mem_filter _ _ (Classical.decPred _), mem_multiplesSet]
  refine and_congr_right fun hx ↦ ⟨fun hxB ⟨_, b, hb, hbx⟩ ↦ ?_, fun hnot hxB ↦ ?_⟩
  · have hb_mem := hb; rw [← (isConsistent_iff.mp hc).2, mem_lcmFinset] at hb_mem
    obtain ⟨a, ha, _, _, hab⟩ := hb_mem
    have hx_lcm := lcmFinset_singleton_subset_of_mem_instanceSupport hx
      (mem_lcmFinset.mpr ⟨a, ha, x, Finset.mem_singleton_self x, rfl⟩)
    rw [Nat.lcm_eq_right (dvd_trans (hab ▸ Nat.dvd_lcm_left a _) hbx)] at hx_lcm; exact hxB hx_lcm
  · exact hnot ⟨pos_of_mem_support hxB, x, hxB, dvd_rfl⟩

/-- Special case 1 (`line 1096`): if `(A, B)` is basic and `L(A) \ {1}` contains only primes,
then `L'(A, B) ⊆ {1}` and `solCount A B ≤ |B| / |A|`. -/
theorem principalSupport_subset_one_of_isBasic_prime_support {A B : CycleSum}
    (hb : IsBasic A B) (hp : ∀ a ∈ A.support, a = 1 ∨ a.Prime) :
    principalSupport A B ⊆ {1} ∧ solCount A B ≤ B.size / A.size := by
  obtain ⟨hinst, hbasic⟩ := isBasic_iff.mp hb; have hA : A ≠ 0 := (isInstance_iff.mp hinst).1
  obtain ⟨a₀, ha₀⟩ := nonempty_support_of_ne_zero hA
  have hsub : principalSupport A B ⊆ {1} := by
    intro x hx; rw [mem_principalSupport] at hx; rcases hx with ⟨hxL, hxB⟩
    rw [Finset.mem_singleton]; by_contra hx1
    obtain ⟨p, hp_prime, hpx⟩ := Nat.exists_prime_and_dvd
      (Nat.lt_of_le_of_ne (pos_of_mem_instanceSupport hxL) (Ne.symm hx1)).ne'
    have hlcm_mem := lcmFinset_singleton_subset_of_mem_instanceSupport hxL
      (mem_lcmFinset.mpr ⟨a₀, ha₀, x, Finset.mem_singleton_self x, rfl⟩)
    obtain ⟨a, ha, hpa⟩ := exists_prime_dvd_mem_support_of_dvd_finsetLcm hp_prime
      (dvd_trans hpx (dvd_trans (Nat.dvd_lcm_right a₀ x) (hbasic _ hlcm_mem)))
    rcases hp a ha with rfl | ha_prime
    · exact hp_prime.ne_one (Nat.dvd_one.mp hpa)
    · have hpeq : p = a := (Nat.prime_dvd_prime_iff_eq hp_prime ha_prime).mp hpa; subst hpeq
      have hx_mem := lcmFinset_singleton_subset_of_mem_instanceSupport hxL
        (mem_lcmFinset.mpr ⟨p, ha, x, Finset.mem_singleton_self x, rfl⟩)
      rw [Nat.lcm_eq_right hpx] at hx_mem; exact hxB hx_mem
  refine ⟨hsub, ?_⟩; by_cases hempty : solutions A B = ∅
  · rw [solCount_def, hempty, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨X₀, hX₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hnpos : 1 ≤ B.size / A.size := by
      rw [← (size_eq_div_of_mem_solutions hA hX₀).1]
      exact Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp fun h ↦
        (isInstance_iff.mp hinst).2 (by
          have hm := (mem_solutions_iff hA).mp hX₀; rw [h, mul_zero] at hm; exact hm.symm))
    let n := B.size / A.size
    have hinj : Set.InjOn (fun X : CycleSum ↦ X.coeff 1) (solutions A B) := fun _ h1 _ h2 hc1 ↦
      eq_of_eq_on_principalSupport_of_mem_solutions hA h1 h2 fun x hx ↦ by
        rw [Finset.mem_singleton.mp (hsub hx)]; exact hc1
    have himg : (solutions A B).image (fun X ↦ X.coeff 1) ⊆
        (Finset.range (n + 1)).erase (n - 1) := by
      intro k hk; obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hk
      have hXsz : X.size = n := (size_eq_div_of_mem_solutions hA hX).1
      have hle : X.coeff 1 ≤ n := by simpa [one_mul, hXsz] using mul_coeff_le_size X 1
      rw [Finset.mem_erase, Finset.mem_range]; refine ⟨fun hnm1 ↦ ?_, Nat.lt_succ_of_le hle⟩
      have hR1 : X - (n - 1) • cycle 1 = 1 := size_eq_one_iff.mp (by
        rw [size_tsub (nsmul_cycle_le_of_le_coeff (le_of_eq hnm1.symm)), hXsz, size_nsmul_eq,
          size_cycle]; omega)
      have hcoeff := congrArg (fun Y : CycleSum ↦ Y.coeff 1) hR1
      rw [coeff_tsub, coeff_nsmul, coeff_cycle_self (by decide), coeff_one, ite_eq_left rfl,
        mul_one, hnm1, Nat.sub_self] at hcoeff; omega
    have hcard := Finset.card_le_card himg; rw [Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hcard
    simpa [solCount_def, n] using hcard

/-- Special case 2 (`line 1102`) part 1: if `(A, B)` is consistent and `1 ∈ L(B)`, then
`L'(A, B) = ∅`. -/
theorem principalSupport_eq_empty_of_isConsistent_of_one_mem {A B : CycleSum}
    (hc : IsConsistent A B) (h1 : 1 ∈ B.support) : principalSupport A B = ∅ := by
  rw [principalSupport_eq_filter_not_mem_multiplesSet hc, Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_multiplesSet] at hx
  exact hx.2 ⟨pos_of_mem_instanceSupport hx.1, 1, h1, one_dvd x⟩

/-- Special case 2 (`line 1102`) repaired part 2: if `(A, B)` is consistent and `1 ∈ L(B)`, then
`solCount A B ≤ 1`. -/
theorem solCount_le_one_of_isConsistent_of_one_mem {A B : CycleSum} (hc : IsConsistent A B)
    (h1 : 1 ∈ B.support) : solCount A B ≤ 1 := by
  have hA : A ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).1
  have hps := principalSupport_eq_empty_of_isConsistent_of_one_mem hc h1
  rw [solCount_def, Finset.card_le_one]; exact fun _ hX _ hX' ↦
    eq_of_eq_on_principalSupport_of_mem_solutions hA hX hX' fun x hx ↦
      absurd (hps ▸ hx) (Finset.notMem_empty x)

private lemma coeff_mul_one (A X : CycleSum) : (A * X).coeff 1 = A.coeff 1 * X.coeff 1 := by
  rw [coeff_mul_gcd]; have hterm : ∀ a ∈ A.support, (∑ x ∈ X.support,
      if Nat.lcm a x = 1 then Nat.gcd a x * A.coeff a * X.coeff x else 0) =
      if a = 1 then A.coeff 1 * X.coeff 1 else 0 := by
    intro a ha; split_ifs with ha1
    · subst ha1; by_cases hx1 : 1 ∈ X.support
      · rw [Finset.sum_eq_single 1 _ (fun h ↦ absurd hx1 h)]
        · simp
        · intro x hx _; rw [ite_eq_right_iff]; intro h
          have := Nat.le_of_dvd (by decide) (h ▸ Nat.dvd_lcm_right 1 x)
          have := pos_of_mem_support hx; omega
      · rw [coeff_eq_zero_of_notMem_support hx1, mul_zero]; exact Finset.sum_eq_zero fun x hx ↦ by
          rw [ite_eq_right_iff]; intro h; rw [Nat.lcm_one_left] at h; exact absurd (h ▸ hx) hx1
    · exact Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right_iff]; intro h; have := Nat.le_of_dvd (by decide) (h ▸ Nat.dvd_lcm_left a x)
        have := pos_of_mem_support ha; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs with ha1
  · rfl
  · rw [coeff_eq_zero_of_notMem_support ha1, zero_mul]

/-- Erratum 4 disproof (`line 1102`): `(2 C_1 + C_3, C_1 + 8 C_3)` is consistent with
`1 ∈ L(B)` and `|A| ∣ |B|`, yet `sol(A, B) = ∅` and `solCount A B = 0 ≠ 1`. -/
theorem not_solCount_eq_one_of_isConsistent_of_one_mem :
    let A := 2 • cycle 1 + cycle 3; let B := cycle 1 + 8 • cycle 3
    IsConsistent A B ∧ 1 ∈ B.support ∧ A.size ∣ B.size ∧
      solutions A B = ∅ ∧ solCount A B = 0 ∧ solCount A B ≠ 1 := by
  dsimp only
  have hne : ∀ c₁ c₃ : ℕ, 0 < c₁ → c₁ • cycle 1 + c₃ • cycle 3 ≠ 0 := fun c₁ c₃ hc h ↦ by
    have := congrArg (fun Y : CycleSum ↦ Y.coeff 1) h
    rw [coeff_add, coeff_nsmul, coeff_nsmul, coeff_cycle_self (by decide),
      coeff_cycle_ne (by decide), coeff_zero_left] at this; omega
  have hA_ne : 2 • cycle 1 + cycle 3 ≠ 0 := by simpa only [one_smul] using hne 2 1 (by decide)
  have hB_ne : cycle 1 + 8 • cycle 3 ≠ 0 := by simpa only [one_smul] using hne 1 8 (by decide)
  have hsuppA : (2 • cycle 1 + cycle 3).support = {1, 3} := by
    rw [support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; rfl
  have hsuppB : (cycle 1 + 8 • cycle 3).support = {1, 3} := by
    rw [support_add, support_nsmul_pos (by decide), support_cycle_pos (by decide),
      support_cycle_pos (by decide)]; rfl
  have hszA : (2 • cycle 1 + cycle 3).size = 5 := by
    rw [size.map_add, size_nsmul_eq, size_cycle, size_cycle]
  have hszB : (cycle 1 + 8 • cycle 3).size = 25 := by
    rw [size.map_add, size_nsmul_eq, size_cycle, size_cycle]
  have h1L : 1 ∈ instanceSupport (2 • cycle 1 + cycle 3) (cycle 1 + 8 • cycle 3) := by
    rw [mem_instanceSupport, hszA, hszB, hsuppA, hsuppB]
    refine ⟨by decide, by decide, fun m hm ↦ ?_⟩
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_lcmFinset.mp hm; rw [Finset.mem_singleton.mp hy]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · decide
    · rw [Finset.mem_singleton.mp ha']; decide
  have hcons : IsConsistent (2 • cycle 1 + cycle 3) (cycle 1 + 8 • cycle 3) := by
    rw [isConsistent_iff]; refine ⟨isInstance_iff.mpr ⟨hA_ne, hB_ne⟩,
      Finset.Subset.antisymm (lcmFinset_support_instanceSupport_subset _ _) fun b hb ↦ ?_⟩
    rw [hsuppB, Finset.mem_insert, Finset.mem_singleton] at hb; rw [mem_lcmFinset]
    rcases hb with rfl | rfl
    · exact ⟨1, by rw [hsuppA]; decide, 1, h1L, rfl⟩
    · exact ⟨3, by rw [hsuppA]; decide, 1, h1L, rfl⟩
  have hsol : solutions (2 • cycle 1 + cycle 3) (cycle 1 + 8 • cycle 3) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro X hX
    have hc1 := congrArg (fun Y : CycleSum ↦ Y.coeff 1) ((mem_solutions_iff hA_ne).mp hX)
    rw [coeff_mul_one, coeff_add, coeff_nsmul, coeff_cycle_self (by decide),
      coeff_cycle_ne (by decide), coeff_add, coeff_nsmul, coeff_cycle_self (by decide),
      coeff_cycle_ne (by decide)] at hc1; omega
  exact ⟨hcons, by rw [hsuppB]; decide, by rw [hszA, hszB]; decide, hsol,
    by rw [solCount_def, hsol, Finset.card_empty], by rw [solCount_def, hsol]; decide⟩

/-! ### Section 6: Distinct-Length Target Cycles (`line 1128`) -/

/-- `filterByPadicVal B p v` and `B - filterByPadicVal B p v` preserve `∀ b, B.coeff b ≤ 1`. -/
theorem filterByPadicVal_coeff_le_one {B : CycleSum} (hB : ∀ b, B.coeff b ≤ 1) (p v : ℕ) :
    (∀ b, (filterByPadicVal B p v).coeff b ≤ 1) ∧
      (∀ b, (B - filterByPadicVal B p v).coeff b ≤ 1) := by
  refine ⟨fun b ↦ ?_, fun b ↦ by rw [coeff_tsub]; exact (Nat.sub_le _ _).trans (hB b)⟩
  rw [coeff_filterByPadicVal]; split_ifs
  · exact hB b
  · exact Nat.zero_le 1

/-- `cycleDiv B d` preserves `∀ b, B.coeff b ≤ 1`. -/
theorem cycleDiv_coeff_le_one {B : CycleSum} (hB : ∀ b, B.coeff b ≤ 1) (d b : ℕ) :
    (cycleDiv B d).coeff b ≤ 1 := by rw [coeff_cycleDiv]; exact hB (d * b)

/-- Distinct-length target cycles (`line 1128`): if `(A, B)` is basic and every cycle length in
`B` has multiplicity at most `1`, then `sol(A, B) ⊆ {1}` (in particular `solCount A B ≤ 1` and
every solution equals `1`). -/
theorem solutions_subset_one_of_isBasic_of_coeff_le_one {A B : CycleSum}
    (hb : IsBasic A B) (hB : ∀ b, B.coeff b ≤ 1) : solutions A B ⊆ {1} := by
  obtain ⟨hinst, hbasic⟩ := isBasic_iff.mp hb; have hA : A ≠ 0 := (isInstance_iff.mp hinst).1
  obtain ⟨a₀, ha₀⟩ := nonempty_support_of_ne_zero hA
  intro X hX; have hAX : A * X = B := (mem_solutions_iff hA).mp hX
  have hcop : ∀ a ∈ A.support, ∀ x ∈ X.support, Nat.Coprime a x := by
    intro a ha x hx; let b := Nat.lcm a x; have ha_pos : 0 < a := pos_of_mem_support ha
    have hb_pos : 0 < b := Nat.lcm_pos ha_pos (pos_of_mem_support hx)
    have hterm : a * A.coeff a * (x * X.coeff x) ≤ b * B.coeff b := by
      rw [← hAX, mul_coeff_mul]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx); simp [b]
    have hax_le : a * x ≤ b := by
      calc a * x = (a * 1) * (x * 1) := by ring
        _ ≤ (a * A.coeff a) * (x * X.coeff x) := Nat.mul_le_mul
          (Nat.mul_le_mul_left a (mem_support_iff.mp ha))
          (Nat.mul_le_mul_left x (mem_support_iff.mp hx))
        _ ≤ b * B.coeff b := hterm
        _ ≤ b := by simpa only [mul_one] using Nat.mul_le_mul_left b (hB b)
    rw [← Nat.gcd_mul_lcm a x, ← one_mul b] at hax_le; exact Nat.le_antisymm
      ((Nat.mul_le_mul_right_iff hb_pos).mp hax_le) (Nat.gcd_pos_of_pos_left x ha_pos)
  have hXsup : ∀ x ∈ X.support, x = 1 := by
    intro x hx; by_contra hx1; obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd
      (Nat.lt_of_le_of_ne (pos_of_mem_support hx) (Ne.symm hx1)).ne'
    have hlcm_B : Nat.lcm a₀ x ∈ B.support := by
      rw [← hAX, support_mul, mem_lcmFinset]; exact ⟨a₀, ha₀, x, hx, rfl⟩
    obtain ⟨a, ha, hpa⟩ := exists_prime_dvd_mem_support_of_dvd_finsetLcm hp
      (dvd_trans hpx (dvd_trans (Nat.dvd_lcm_right a₀ x) (hbasic _ hlcm_B)))
    exact hp.not_dvd_one ((hcop a ha x hx) ▸ Nat.dvd_gcd hpa hpx)
  obtain ⟨x₀, hx₀⟩ := nonempty_support_of_ne_zero (A := X) fun h ↦ by
    rw [h, mul_zero] at hAX; exact (isInstance_iff.mp hinst).2 hAX.symm
  have hXeq : X = X.coeff 1 • 1 := by
    have hX_sub : X.support = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(hXsup x₀ hx₀) ▸ hx₀, hXsup⟩
    nth_rw 1 [eq_sum_coeff_smul_cycle hX_sub.subset]; rw [Finset.sum_singleton, one_eq_cycle_one]
  have hn_le : X.coeff 1 ≤ 1 := by
    have hc := congrArg (fun Y : CycleSum ↦ Y.coeff a₀)
      (show X.coeff 1 • A = B by rw [← hAX]; nth_rw 2 [hXeq]; rw [mul_smul_comm, mul_one])
    rw [coeff_nsmul] at hc; have hBa₀ := hB a₀
    have := Nat.le_mul_of_pos_right (X.coeff 1) (mem_support_iff.mp ha₀); omega
  rw [Finset.mem_singleton, hXeq,
    le_antisymm hn_le (mem_support_iff.mp ((hXsup x₀ hx₀) ▸ hx₀)), one_smul]

/-- Distinct-length target cycles (`line 1128`, general case via decomposition): for every `A ≠ 0`
and `B` such that every cycle length in `B` has multiplicity at most `1`, `solCount A B ≤ 1`. -/
theorem solCount_le_one_of_coeff_le_one {A B : CycleSum} (hA : A ≠ 0) (hB : ∀ b, B.coeff b ≤ 1) :
    solCount A B ≤ 1 := by
  by_cases hB0 : B = 0
  · subst hB0; rw [solCount_def]
    refine (Finset.card_le_card (t := {0}) fun X hX ↦ ?_).trans (by simp)
    rw [Finset.mem_singleton, ← size_eq_zero_iff]
    have hsz : A.size * X.size = 0 := by
      rw [← size.map_mul, (mem_solutions_iff hA).mp hX, size.map_zero]
    exact (mul_eq_zero.mp hsz).resolve_left (mt size_eq_zero_iff.mp hA)
  by_cases hc : IsConsistent A B
  · rcases exists_basic_disjointDecomposition_or_empty_with_inv (P := fun C ↦ ∀ b, C.coeff b ≤ 1)
        (fun _ p v hC ↦ filterByPadicVal_coeff_le_one hC p v)
        (fun _ d hC b ↦ cycleDiv_coeff_le_one hC d b) hc hB with
      hempty | ⟨L, _, hb, hPL, _, hcnt⟩
    · simp [solCount_def, hempty]
    · rw [hcnt]
      have hprod : ∀ M : List ℕ, (∀ x ∈ M, x ≤ 1) → M.prod ≤ 1 := by
        intro M; induction M with
        | nil => simp
        | cons x M ih =>
          intro h; have hx := h x List.mem_cons_self
          have hM := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
          simp only [List.prod_cons]; simpa using Nat.mul_le_mul hx hM
      refine hprod _ fun x hx ↦ ?_
      obtain ⟨t, htL, rfl⟩ := List.mem_map.mp hx; rw [solCount_def]
      exact (Finset.card_le_card (solutions_subset_one_of_isBasic_of_coeff_le_one
        ((isBasicDecomposition_iff.mp hb).2 t htL) (hPL t htL))).trans (by simp)
  · rw [solCount_def, solutions_eq_empty_of_not_isConsistent (isInstance_iff.mpr ⟨hA, hB0⟩) hc]
    simp

end CycleSum

end Papers.arxiv_2504_11943

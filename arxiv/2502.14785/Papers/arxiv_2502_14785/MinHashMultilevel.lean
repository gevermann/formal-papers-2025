module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrashekar Muniyappa, Kendall Willets,
   Sriraman Krishnamoorthy, "Real-Time Device Reach Forecasting Using HLL and MinHash Data
   Sketches", arXiv:2502.14785, https://arxiv.org/abs/2502.14785, DOI:
   https://doi.org/10.1109/ISCMI51676.2020.9311573. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14785.Targeting
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Foundations.Data.BitString.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multilevel MinHash Signatures, Intermediate Intersection Aggregation, and SIMD Equivalence

Formalizes the multi-bin MinHash sketch, exact union aggregation (`mhagg`), multilevel
intermediate intersection signatures (`mh_jaccard`, Section III.B and Appendix `paper.md:144,
221-245`), arbitrary-width SIMD vectorized equivalence (SSE2/AVX2/AVX-512, `paper.md:117,225`),
exact multilevel Broder collision probability for arbitrary intersection trees and CNF queries,
and the structural bias when unioning intermediate intersection signatures, from
"Real-Time Device Reach Forecasting Using HLL and MinHash Data Sketches" (`arXiv:2502.14785`).

## Main definitions

* `Papers.arxiv_2502_14785.minHashSig` and `mhAgg`: `k`-bin MinHash signatures and pointwise-min
  union aggregation (`mhagg`).
* `Papers.arxiv_2502_14785.mhInterBin`, `mhInterSig`, `mhInterFamilyBin`, `mhInterFamilySig`:
  sentinel-guarded intermediate intersection signatures (`mh_jaccard`, Appendix `paper.md:221-245`).
* `Papers.arxiv_2502_14785.InterTree`: arbitrary binary aggregation trees of multilevel
  intersections (Figure 1, Section III.B).
* `Papers.arxiv_2502_14785.mhBitmask`, `mhMatchCount`, `jaccardRatio`: Jaccard match bitmask and
  fraction of matched bins (`paper.md:144`).
* `Papers.arxiv_2502_14785.mhInterSimd` and `mhAggSimd`: `w`-lane SIMD vectorized MinHash
  operations via `Cslib.BitString.blocksEquiv`.

## Main results

* `Papers.arxiv_2502_14785.minHashSig_union` and `minHashSig_biUnion`: `mhAgg` computes the
  exact MinHash signature of any finite union.
* `Papers.arxiv_2502_14785.InterTree.evalBin_eq_mhInterFamilyBin`: multilevel intermediate
  intersection signatures are invariant to tree shape, nesting depth, and operand ordering.
* `Papers.arxiv_2502_14785.blocksEquiv_symm_mhInterSimd` and `jaccardRatio_simd`: bit-for-bit
  equivalence between `w`-lane SIMD processing and scalar bin-wise MinHash aggregation.
* `Papers.arxiv_2502_14785.prob_mhInterFamilyBin_ne_top` and `prob_cnf_multilevel_ne_top`:
  exact multilevel Broder theorem showing match probability equals `multiJaccard` on arbitrary
  nested intersections and CNF queries.
* `Papers.arxiv_2502_14785.mhAgg_mhInterBin_ne_minHash_union_inter` and
  `union_of_inter_intermediate_prob_eq_three_fourths`: explicit `Fin 4` proof that unioning
  intermediate intersection signatures via `mhAgg` does not preserve MinHash semantics.
-/

public section

namespace Papers.arxiv_2502_14785

section UpstreamMinHashRecalls

variable {α : Type*} [LinearOrder α]

/-- Direct reference to upstream `Cslib.Probability.minHash`. -/
public abbrev minHash (σ : Equiv.Perm α) (A : Finset α) : WithTop α :=
  Cslib.Probability.minHash σ A

/-- Upstream recall of Broder's theorem (`Cslib.Probability.collisionProb_minHash`). -/
theorem collisionProb_minHash [Fintype α] (A B : Finset α) :
    Cslib.Probability.collisionProb (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α))
      Cslib.Probability.minHash A B = Cslib.Probability.jaccard A B :=
  Cslib.Probability.collisionProb_minHash A B

/-- Upstream recall of MinHash locality sensitivity
(`Cslib.Probability.isLocalitySensitive_minHash`). -/
theorem isLocalitySensitive_minHash [Fintype α] (d₁ d₂ : ℝ) :
    Cslib.Probability.IsLocalitySensitive
      (Cslib.Probability.collisionProb (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α))
        Cslib.Probability.minHash)
      (fun A B => 1 - (Cslib.Probability.jaccard A B : ℝ) ≤ d₁)
      (fun A B => d₂ ≤ 1 - (Cslib.Probability.jaccard A B : ℝ))
      (1 - d₁) (1 - d₂) :=
  Cslib.Probability.isLocalitySensitive_minHash d₁ d₂

/-- Upstream recall of MinHash banding S-curve
(`Cslib.Probability.orCollisionProb_andHash_minHash`). -/
theorem orCollisionProb_andHash_minHash [Fintype α] (r b : ℕ) (A B : Finset α) :
    Cslib.Probability.orCollisionProb
      (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)) r)
      (Cslib.Probability.andHash Cslib.Probability.minHash r) b A B =
      Cslib.Probability.sCurve r b (Cslib.Probability.jaccard A B) :=
  Cslib.Probability.orCollisionProb_andHash_minHash r b A B

end UpstreamMinHashRecalls

section MultiBinUnion

variable {α ι : Type*} [LinearOrder α]

/-- Exact union homomorphism for a single MinHash permutation:
`minHash σ (A ∪ B) = min (minHash σ A) (minHash σ B)`. -/
theorem minHash_union (σ : Equiv.Perm α) (A B : Finset α) :
    Cslib.Probability.minHash σ (A ∪ B) =
      min (Cslib.Probability.minHash σ A) (Cslib.Probability.minHash σ B) := by
  simpa [Cslib.Probability.minHash] using
    (Finset.inf_union (s₁ := A) (s₂ := B) (f := fun a => (σ a : WithTop α)))

/-- Exact multi-set union homomorphism for a single MinHash permutation:
`minHash σ (I.biUnion S) = I.inf (fun i ↦ minHash σ (S i))`. -/
theorem minHash_biUnion (σ : Equiv.Perm α) (I : Finset ι) (S : ι → Finset α) :
    Cslib.Probability.minHash σ (I.biUnion S) =
      I.inf (fun i => Cslib.Probability.minHash σ (S i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Cslib.Probability.minHash_empty]
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, minHash_union, Finset.inf_insert, ih]

/-- A `k`-bin MinHash signature of a finite set `A` under `k` permutations `σs`. -/
def minHashSig {k : ℕ} (σs : Fin k → Equiv.Perm α) (A : Finset α) : Fin k → WithTop α :=
  fun j => Cslib.Probability.minHash (σs j) A

/-- Bin `j` of a `k`-bin MinHash signature equals `Cslib.Probability.minHash (σs j) A`. -/
theorem minHashSig_apply {k : ℕ} (σs : Fin k → Equiv.Perm α) (A : Finset α) (j : Fin k) :
    minHashSig σs A j = Cslib.Probability.minHash (σs j) A := by
  rfl

/-- Pointwise-minimum union aggregation of two `k`-bin MinHash signatures (`mhagg`,
Section III.B, `paper.md:137`). -/
def mhAgg {k : ℕ} (s₁ s₂ : Fin k → WithTop α) : Fin k → WithTop α :=
  fun j => min (s₁ j) (s₂ j)

/-- The `k`-bin MinHash signature of the empty set is `⊤` in every bin. -/
@[simp]
theorem minHashSig_empty {k : ℕ} (σs : Fin k → Equiv.Perm α) :
    minHashSig σs ∅ = fun _ => ⊤ := by
  funext j
  simp [minHashSig]

/-- Exact union homomorphism (`mhagg`): merging `k`-bin MinHash signatures of `A` and `B` via
pointwise `min` yields the exact MinHash signature of `A ∪ B`. -/
theorem minHashSig_union {k : ℕ} (σs : Fin k → Equiv.Perm α) (A B : Finset α) :
    minHashSig σs (A ∪ B) = mhAgg (minHashSig σs A) (minHashSig σs B) := by
  funext j
  exact minHash_union (σs j) A B

/-- Exact multi-set union homomorphism for `k`-bin MinHash signatures. -/
theorem minHashSig_biUnion {k : ℕ} (σs : Fin k → Equiv.Perm α) (I : Finset ι)
    (S : ι → Finset α) (j : Fin k) :
    minHashSig σs (I.biUnion S) j = I.inf (fun i => minHashSig σs (S i) j) := by
  exact minHash_biUnion (σs j) I S

/-- `mhAgg` is commutative. -/
theorem mhAgg_comm {k : ℕ} (s₁ s₂ : Fin k → WithTop α) : mhAgg s₁ s₂ = mhAgg s₂ s₁ := by
  funext j
  exact min_comm (s₁ j) (s₂ j)

/-- `mhAgg` is associative. -/
theorem mhAgg_assoc {k : ℕ} (s₁ s₂ s₃ : Fin k → WithTop α) :
    mhAgg (mhAgg s₁ s₂) s₃ = mhAgg s₁ (mhAgg s₂ s₃) := by
  funext j
  exact min_assoc (s₁ j) (s₂ j) (s₃ j)

/-- `mhAgg` is idempotent. -/
@[simp]
theorem mhAgg_self {k : ℕ} (s : Fin k → WithTop α) : mhAgg s s = s := by
  funext j
  exact min_self (s j)

/-- The empty-set signature `fun _ ↦ ⊤` is a left identity for `mhAgg`. -/
@[simp]
theorem mhAgg_top_left {k : ℕ} (s : Fin k → WithTop α) : mhAgg (fun _ => ⊤) s = s := by
  funext j
  exact top_inf_eq (s j)

/-- The empty-set signature `fun _ ↦ ⊤` is a right identity for `mhAgg`. -/
@[simp]
theorem mhAgg_top_right {k : ℕ} (s : Fin k → WithTop α) : mhAgg s (fun _ => ⊤) = s := by
  funext j
  exact inf_top_eq (s j)

end MultiBinUnion

section IntermediateIntersection

variable {α ι : Type*} [DecidableEq α]

/-- Single-bin intermediate intersection operation (`mh_jaccard`, Section III.B and Appendix,
`paper.md:144,221-245`): preserves a non-sentinel rank `a` if both bins agree on `a`, and returns
the unmatched sentinel `⊤` (corresponding to `0` with the `pb[j] == 0` guard in the C code) on
any mismatch or prior sentinel. -/
def mhInterBin (x y : WithTop α) : WithTop α :=
  match x, y with
  | (a : α), (b : α) => if a = b then (a : WithTop α) else ⊤
  | _, _ => ⊤

/-- Sentinel absorption on the left: matching against `⊤` always yields `⊤`. -/
@[simp]
theorem mhInterBin_top_left (x : WithTop α) : mhInterBin ⊤ x = ⊤ := by
  rfl

/-- Sentinel absorption on the right: matching against `⊤` always yields `⊤`. -/
@[simp]
theorem mhInterBin_top_right (x : WithTop α) : mhInterBin x ⊤ = ⊤ := by
  cases x <;> rfl

/-- Matching two non-sentinel ranks keeps their common rank or yields `⊤`. -/
theorem mhInterBin_coe_coe (a b : α) :
    mhInterBin (a : WithTop α) (b : WithTop α) = if a = b then (a : WithTop α) else ⊤ := by
  rfl

/-- `mhInterBin` is commutative. -/
theorem mhInterBin_comm (x y : WithTop α) : mhInterBin x y = mhInterBin y x := by
  cases x with
  | top => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      simp only [mhInterBin_coe_coe]
      by_cases h : a = b
      · subst h
        simp
      · have h' : b ≠ a := Ne.symm h
        simp [h, h']

/-- `mhInterBin` is associative: multilevel intermediate intersection does not depend on
parenthesization. -/
theorem mhInterBin_assoc (x y z : WithTop α) :
    mhInterBin (mhInterBin x y) z = mhInterBin x (mhInterBin y z) := by
  cases x with
  | top => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      cases z with
      | top => simp
      | coe c =>
        simp only [mhInterBin_coe_coe]
        by_cases hab : a = b
        · subst hab
          by_cases hbc : a = c <;> simp [hbc, mhInterBin_coe_coe]
        · by_cases hbc : b = c
          · subst hbc
            simp [hab, mhInterBin_coe_coe]
          · simp [hab, hbc]

/-- `mhInterBin` is idempotent. -/
@[simp]
theorem mhInterBin_self (x : WithTop α) : mhInterBin x x = x := by
  cases x with
  | top => rfl
  | coe a => simp [mhInterBin_coe_coe]

/-- Exact characterization of when `mhInterBin x y` equals a non-sentinel rank `(a : WithTop α)`. -/
theorem mhInterBin_eq_coe_iff {x y : WithTop α} {a : α} :
    mhInterBin x y = (a : WithTop α) ↔ x = (a : WithTop α) ∧ y = (a : WithTop α) := by
  cases x with
  | top => simp
  | coe u =>
    cases y with
    | top => simp
    | coe v =>
      simp only [mhInterBin_coe_coe]
      by_cases huv : u = v
      · subst huv
        simp
      · simp only [huv, ↓reduceIte, WithTop.top_ne_coe, WithTop.coe_inj, false_iff, not_and]
        intro h1 h2
        exact huv (h1.trans h2.symm)

/-- Sentinel-guard invariant (Appendix `paper.md:235-239`): `mhInterBin x y` is matched
(`≠ ⊤`) if and only if both inputs are matched (`≠ ⊤`) and equal. -/
theorem mhInterBin_ne_top_iff {x y : WithTop α} :
    mhInterBin x y ≠ ⊤ ↔ x ≠ ⊤ ∧ y ≠ ⊤ ∧ x = y := by
  cases x with
  | top => simp
  | coe u =>
    cases y with
    | top => simp
    | coe v =>
      simp only [mhInterBin_coe_coe, ne_eq, WithTop.coe_ne_top, not_false_eq_true, true_and,
        WithTop.coe_inj]
      by_cases huv : u = v <;> simp [huv]

/-- Multi-bin intermediate intersection signature (`mh_jaccard` applied across `k` bins). -/
def mhInterSig {k : ℕ} (s₁ s₂ : Fin k → WithTop α) : Fin k → WithTop α :=
  fun j => mhInterBin (s₁ j) (s₂ j)

/-- `mhInterSig` is commutative. -/
theorem mhInterSig_comm {k : ℕ} (s₁ s₂ : Fin k → WithTop α) :
    mhInterSig s₁ s₂ = mhInterSig s₂ s₁ := by
  funext j
  exact mhInterBin_comm (s₁ j) (s₂ j)

/-- `mhInterSig` is associative. -/
theorem mhInterSig_assoc {k : ℕ} (s₁ s₂ s₃ : Fin k → WithTop α) :
    mhInterSig (mhInterSig s₁ s₂) s₃ = mhInterSig s₁ (mhInterSig s₂ s₃) := by
  funext j
  exact mhInterBin_assoc (s₁ j) (s₂ j) (s₃ j)

/-- `mhInterSig` is idempotent. -/
@[simp]
theorem mhInterSig_self {k : ℕ} (s : Fin k → WithTop α) : mhInterSig s s = s := by
  funext j
  exact mhInterBin_self (s j)

end IntermediateIntersection

section IntermediateFamily

variable {α ι : Type*}

/-- Canonical multi-set intermediate intersection bin for any nonempty finite family `f` indexed
by `I`: equals `(a : WithTop α)` if every `i ∈ I` has `f i = a`, and `⊤` otherwise. -/
noncomputable def mhInterFamilyBin (I : Finset ι) (hI : I.Nonempty) (f : ι → WithTop α) :
    WithTop α := by
  classical
  exact if ∃ a : α, ∀ i ∈ I, f i = (a : WithTop α) then f hI.choose else ⊤

/-- Characterization of when `mhInterFamilyBin` equals a non-sentinel rank `a`. -/
theorem mhInterFamilyBin_eq_coe_iff {I : Finset ι} (hI : I.Nonempty) {f : ι → WithTop α}
    {a : α} :
    mhInterFamilyBin I hI f = (a : WithTop α) ↔ ∀ i ∈ I, f i = (a : WithTop α) := by
  classical
  rw [mhInterFamilyBin]
  split_ifs with h
  · constructor
    · intro heq i hi
      obtain ⟨b, hb⟩ := h
      have hba : (b : WithTop α) = (a : WithTop α) := (hb hI.choose hI.choose_spec).symm.trans heq
      exact (hb i hi).trans hba
    · intro hall
      exact hall hI.choose hI.choose_spec
  · constructor
    · intro htop
      exact (WithTop.top_ne_coe htop).elim
    · intro hall
      exact (h ⟨a, hall⟩).elim

/-- Characterization of when `mhInterFamilyBin` is matched (`≠ ⊤`). -/
theorem mhInterFamilyBin_ne_top_iff {I : Finset ι} (hI : I.Nonempty) {f : ι → WithTop α} :
    mhInterFamilyBin I hI f ≠ ⊤ ↔ ∃ a : α, ∀ i ∈ I, f i = (a : WithTop α) := by
  constructor
  · intro hne
    cases hval : mhInterFamilyBin I hI f with
    | top => exact (hne hval).elim
    | coe a => exact ⟨a, (mhInterFamilyBin_eq_coe_iff hI).1 hval⟩
  · rintro ⟨a, ha⟩
    rw [(mhInterFamilyBin_eq_coe_iff hI).2 ha]
    exact WithTop.coe_ne_top

/-- On a singleton index set `{i}`, `mhInterFamilyBin` returns `f i`. -/
@[simp]
theorem mhInterFamilyBin_singleton (i : ι) (f : ι → WithTop α) :
    mhInterFamilyBin {i} (Finset.singleton_nonempty i) f = f i := by
  cases hval : f i with
  | top =>
    by_contra hne
    obtain ⟨a, ha⟩ := (mhInterFamilyBin_ne_top_iff (Finset.singleton_nonempty i)).1 hne
    have := ha i (Finset.mem_singleton_self i)
    rw [hval] at this
    exact WithTop.top_ne_coe this
  | coe a =>
    exact (mhInterFamilyBin_eq_coe_iff (Finset.singleton_nonempty i)).2
      (fun j hj => by rw [Finset.mem_singleton.1 hj, hval])

/-- Step recurrence for `mhInterFamilyBin`: inserting index `i` applies `mhInterBin`. -/
theorem mhInterFamilyBin_insert [DecidableEq α] [DecidableEq ι] (i : ι) {I : Finset ι}
    (hI : I.Nonempty) (f : ι → WithTop α) :
    mhInterFamilyBin (insert i I) (Finset.insert_nonempty i I) f =
      mhInterBin (f i) (mhInterFamilyBin I hI f) := by
  cases hval : mhInterBin (f i) (mhInterFamilyBin I hI f) with
  | top =>
    by_contra hne
    obtain ⟨a, ha⟩ := (mhInterFamilyBin_ne_top_iff (Finset.insert_nonempty i I)).1 hne
    have hfi : f i = (a : WithTop α) := ha i (Finset.mem_insert_self i I)
    have hfI : mhInterFamilyBin I hI f = (a : WithTop α) :=
      (mhInterFamilyBin_eq_coe_iff hI).2 (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have hcoe : mhInterBin (f i) (mhInterFamilyBin I hI f) = (a : WithTop α) :=
      mhInterBin_eq_coe_iff.2 ⟨hfi, hfI⟩
    rw [hval] at hcoe
    exact WithTop.top_ne_coe hcoe
  | coe a =>
    obtain ⟨hfi, hfI⟩ := mhInterBin_eq_coe_iff.1 hval
    have hallI := (mhInterFamilyBin_eq_coe_iff hI).1 hfI
    refine (mhInterFamilyBin_eq_coe_iff (Finset.insert_nonempty i I)).2 ?_
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hjI
    · exact hfi
    · exact hallI j hjI

/-- Splitting a nonempty family into two nonempty subfamilies corresponds to applying
`mhInterBin` to their intermediate intersection signatures (Figure 1, Section III.B). -/
theorem mhInterFamilyBin_union [DecidableEq α] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h₁ : I₁.Nonempty) (h₂ : I₂.Nonempty) (f : ι → WithTop α) :
    mhInterFamilyBin (I₁ ∪ I₂) (h₁.mono Finset.subset_union_left) f =
      mhInterBin (mhInterFamilyBin I₁ h₁ f) (mhInterFamilyBin I₂ h₂ f) := by
  cases hval : mhInterBin (mhInterFamilyBin I₁ h₁ f) (mhInterFamilyBin I₂ h₂ f) with
  | top =>
    by_contra hne
    obtain ⟨a, ha⟩ :=
      (mhInterFamilyBin_ne_top_iff (h₁.mono Finset.subset_union_left)).1 hne
    have h1a : mhInterFamilyBin I₁ h₁ f = (a : WithTop α) :=
      (mhInterFamilyBin_eq_coe_iff h₁).2 (fun j hj => ha j (Finset.mem_union_left _ hj))
    have h2a : mhInterFamilyBin I₂ h₂ f = (a : WithTop α) :=
      (mhInterFamilyBin_eq_coe_iff h₂).2 (fun j hj => ha j (Finset.mem_union_right _ hj))
    have hcoe : mhInterBin (mhInterFamilyBin I₁ h₁ f) (mhInterFamilyBin I₂ h₂ f) =
        (a : WithTop α) := mhInterBin_eq_coe_iff.2 ⟨h1a, h2a⟩
    rw [hval] at hcoe
    exact WithTop.top_ne_coe hcoe
  | coe a =>
    obtain ⟨h1a, h2a⟩ := mhInterBin_eq_coe_iff.1 hval
    have hall1 := (mhInterFamilyBin_eq_coe_iff h₁).1 h1a
    have hall2 := (mhInterFamilyBin_eq_coe_iff h₂).1 h2a
    refine (mhInterFamilyBin_eq_coe_iff (h₁.mono Finset.subset_union_left)).2 ?_
    intro j hj
    rcases Finset.mem_union.1 hj with hj1 | hj2
    · exact hall1 j hj1
    · exact hall2 j hj2

/-- Multi-bin intermediate intersection signature for a nonempty finite family of `k`-bin
signatures. -/
noncomputable def mhInterFamilySig {k : ℕ} (I : Finset ι) (hI : I.Nonempty)
    (sigs : ι → Fin k → WithTop α) : Fin k → WithTop α :=
  fun j => mhInterFamilyBin I hI (fun i => sigs i j)

/-- Bin `j` of `mhInterFamilySig` applies `mhInterFamilyBin` pointwise to the `j`-th bins. -/
theorem mhInterFamilySig_apply {k : ℕ} (I : Finset ι) (hI : I.Nonempty)
    (sigs : ι → Fin k → WithTop α) (j : Fin k) :
    mhInterFamilySig I hI sigs j = mhInterFamilyBin I hI (fun i => sigs i j) := by
  rfl

end IntermediateFamily

section InterTrees

variable {α : Type*} [DecidableEq α]

/-- Arbitrary binary aggregation tree of multilevel intersections (Figure 1, Section III.B,
`paper.md:144-150`). -/
inductive InterTree (β : Type*)
  /-- Base leaf holding a first-level sketch or set. -/
  | leaf (val : β)
  /-- Intermediate intersection node combining two subtrees. -/
  | inter (left right : InterTree β)

/-- List of all leaves appearing in an `InterTree`. -/
def InterTree.leaves {β : Type*} : InterTree β → List β
  | .leaf x => [x]
  | .inter l r => l.leaves ++ r.leaves

/-- Every `InterTree` has at least one leaf. -/
theorem InterTree.leaves_ne_nil {β : Type*} (t : InterTree β) : t.leaves ≠ [] := by
  induction t with
  | leaf x => simp [InterTree.leaves]
  | inter l _ ihl _ => simp [InterTree.leaves, ihl]

/-- Apply a function `f` to every leaf of an `InterTree`, preserving its tree structure. -/
def InterTree.map {β γ : Type*} (f : β → γ) : InterTree β → InterTree γ
  | .leaf x => .leaf (f x)
  | .inter l r => .inter (l.map f) (r.map f)

/-- Mapping `f` over an `InterTree` maps `f` over its leaf list. -/
theorem InterTree.leaves_map {β γ : Type*} (f : β → γ) (t : InterTree β) :
    (t.map f).leaves = t.leaves.map f := by
  induction t with
  | leaf x => rfl
  | inter l r ihl ihr => simp [InterTree.map, InterTree.leaves, ihl, ihr]

/-- Evaluate an `InterTree` of single-bin signatures using multilevel `mhInterBin`. -/
def InterTree.evalBin : InterTree (WithTop α) → WithTop α
  | .leaf x => x
  | .inter l r => mhInterBin l.evalBin r.evalBin

/-- Evaluate an `InterTree` of `k`-bin signatures using multilevel `mhInterSig`. -/
def InterTree.evalSig {k : ℕ} : InterTree (Fin k → WithTop α) → Fin k → WithTop α
  | .leaf s => s
  | .inter l r => mhInterSig l.evalSig r.evalSig

/-- Evaluating a `k`-bin `InterTree` at bin `j` equals evaluating the projected single-bin tree. -/
theorem InterTree.evalSig_apply {k : ℕ} (t : InterTree (Fin k → WithTop α)) (j : Fin k) :
    t.evalSig j = (t.map (fun s => s j)).evalBin := by
  induction t with
  | leaf s => rfl
  | inter l r ihl ihr =>
    simp only [InterTree.evalSig, InterTree.map, InterTree.evalBin, mhInterSig, ihl, ihr]

/-- Exact leaf characterization of `InterTree.evalBin`: the tree evaluates to a non-sentinel rank
`a` if and only if every leaf equals `a`. -/
theorem InterTree.evalBin_eq_coe_iff (t : InterTree (WithTop α)) (a : α) :
    t.evalBin = (a : WithTop α) ↔ ∀ x ∈ t.leaves, x = (a : WithTop α) := by
  induction t with
  | leaf x => simp [InterTree.evalBin, InterTree.leaves]
  | inter l r ihl ihr =>
    simp only [InterTree.evalBin, InterTree.leaves, mhInterBin_eq_coe_iff, ihl, ihr,
      List.mem_append, or_imp, forall_and]

/-- **Tree-order and parenthesization invariance**: any multilevel `InterTree` of single-bin
signatures agrees with the canonical family fold `mhInterFamilyBin` over its set of leaves. -/
theorem InterTree.evalBin_eq_mhInterFamilyBin (t : InterTree (WithTop α)) :
    t.evalBin =
      mhInterFamilyBin t.leaves.toFinset
        ((List.toFinset_nonempty_iff t.leaves).2 t.leaves_ne_nil) id := by
  cases hval : t.evalBin with
  | top =>
    symm
    by_contra hne
    obtain ⟨a, ha⟩ :=
      (mhInterFamilyBin_ne_top_iff ((List.toFinset_nonempty_iff t.leaves).2 t.leaves_ne_nil)).1 hne
    have htree : t.evalBin = (a : WithTop α) :=
      (t.evalBin_eq_coe_iff a).2 (fun x hx => ha x (List.mem_toFinset.2 hx))
    rw [hval] at htree
    exact WithTop.top_ne_coe htree
  | coe a =>
    symm
    refine (mhInterFamilyBin_eq_coe_iff
      ((List.toFinset_nonempty_iff t.leaves).2 t.leaves_ne_nil)).2 ?_
    intro x hx
    exact (t.evalBin_eq_coe_iff a).1 hval x (List.mem_toFinset.1 hx)

/-- Any two multilevel intersection trees with the same leaf set produce the exact same
intermediate signature regardless of nesting depth or associativity. -/
theorem InterTree.evalBin_eq_of_mem_iff {t₁ t₂ : InterTree (WithTop α)}
    (h : ∀ x, x ∈ t₁.leaves ↔ x ∈ t₂.leaves) :
    t₁.evalBin = t₂.evalBin := by
  cases hval : t₁.evalBin with
  | top =>
    symm
    by_contra hne
    cases h2 : t₂.evalBin with
    | top => exact hne h2
    | coe a =>
      have h1 : t₁.evalBin = (a : WithTop α) :=
        (t₁.evalBin_eq_coe_iff a).2 (fun x hx => (t₂.evalBin_eq_coe_iff a).1 h2 x ((h x).1 hx))
      rw [hval] at h1
      exact WithTop.top_ne_coe h1
  | coe a =>
    symm
    exact (t₂.evalBin_eq_coe_iff a).2 (fun x hx => (t₁.evalBin_eq_coe_iff a).1 hval x ((h x).2 hx))

end InterTrees

section BitmaskAndSimd

variable {α : Type*} [DecidableEq α]

/-- Jaccard match bitmask of a `k`-bin intermediate signature: bit `j` is `true` iff bin `j` holds
a matched non-sentinel hash value (`paper.md:144,235-241`). -/
def mhBitmask {k : ℕ} (s : Fin k → WithTop α) : Fin k → Bool :=
  fun j => decide (s j ≠ ⊤)

/-- Number of set bits in the Jaccard match bitmask (`paper.md:144`). -/
def mhMatchCount {k : ℕ} (s : Fin k → WithTop α) : ℕ :=
  (Finset.univ.filter fun j : Fin k => s j ≠ ⊤).card

/-- Jaccard ratio computed from an intermediate MinHash signature by counting matched bits and
dividing by the number of bins `k` (Section III.B, `paper.md:144`). -/
noncomputable def jaccardRatio {k : ℕ} (s : Fin k → WithTop α) : ℝ :=
  (mhMatchCount s : ℝ) / (k : ℝ)

/-- Express `jaccardRatio` as the empirical average of per-bin `{0, 1}` match indicators. -/
theorem jaccardRatio_eq_avg_ite {k : ℕ} (s : Fin k → WithTop α) :
    jaccardRatio s = (∑ j : Fin k, if s j ≠ ⊤ then (1 : ℝ) else 0) / (k : ℝ) := by
  classical
  rw [jaccardRatio, mhMatchCount]
  congr 1
  simp only [Finset.sum_boole]

/-- Bitmask-signature invariant: the bitmask of `mhInterSig s₁ s₂` is the bitwise AND of both
input bitmasks and bin-wise equality (`paper.md:227-241`). -/
theorem mhBitmask_mhInterSig {k : ℕ} (s₁ s₂ : Fin k → WithTop α) (j : Fin k) :
    mhBitmask (mhInterSig s₁ s₂) j =
      (mhBitmask s₁ j && mhBitmask s₂ j && decide (s₁ j = s₂ j)) := by
  apply Bool.eq_iff_iff.2
  simp only [mhBitmask, Bool.and_eq_true, decide_eq_true_eq]
  rw [mhInterSig, mhInterBin_ne_top_iff]
  tauto

/-- `jaccardRatio` is always nonnegative. -/
theorem jaccardRatio_nonneg {k : ℕ} (s : Fin k → WithTop α) : 0 ≤ jaccardRatio s := by
  rw [jaccardRatio]
  positivity

/-- `jaccardRatio` is always at most `1`. -/
theorem jaccardRatio_le_one {k : ℕ} (s : Fin k → WithTop α) : jaccardRatio s ≤ 1 := by
  rw [jaccardRatio]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hle : (mhMatchCount s : ℝ) ≤ (k : ℝ) := by
      have hcard : mhMatchCount s ≤ k := by
        simpa [mhMatchCount] using
          (Finset.card_filter_le (s := (Finset.univ : Finset (Fin k))) (p := fun j => s j ≠ ⊤))
      exact_mod_cast hcard
    exact div_le_one_of_le₀ hle (Nat.cast_nonneg k)

/-- `w`-lane SIMD vectorized intermediate intersection (`w = 4` for 128-bit SSE2 `_mm_cmpeq_epi32`
in the Appendix, `w = 8` for AVX2, `w = 16` for AVX-512; `paper.md:117,225-245`). -/
def mhInterSimd {n w : ℕ} (v₁ v₂ : Fin n → Fin w → WithTop α) : Fin n → Fin w → WithTop α :=
  fun blk lane => mhInterBin (v₁ blk lane) (v₂ blk lane)

omit [DecidableEq α] in
/-- `w`-lane SIMD vectorized union aggregation (`mhagg`). -/
def mhAggSimd [LinearOrder α] {n w : ℕ} (v₁ v₂ : Fin n → Fin w → WithTop α) :
    Fin n → Fin w → WithTop α :=
  fun blk lane => min (v₁ blk lane) (v₂ blk lane)

/-- **Bit-for-bit SIMD intersection equivalence**: packing `n * w` bins into `n` SIMD vectors of
width `w` via `Cslib.BitString.blocksEquiv`, executing lane-wise `mhInterSimd`, and unpacking
produces the exact same intermediate signature as scalar `mhInterSig`. -/
theorem blocksEquiv_symm_mhInterSimd {n w : ℕ} (s₁ s₂ : Fin (n * w) → WithTop α) :
    Cslib.BitString.blocksEquiv.symm
        (mhInterSimd (Cslib.BitString.blocksEquiv s₁) (Cslib.BitString.blocksEquiv s₂)) =
      mhInterSig s₁ s₂ := by
  apply Cslib.BitString.blocksEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext blk lane
  simp only [Cslib.BitString.blocksEquiv_apply, Cslib.BitString.block_apply, mhInterSimd,
    mhInterSig]

omit [DecidableEq α] in
/-- **Bit-for-bit SIMD union equivalence**: `w`-lane SIMD union aggregation `mhAggSimd` matches
scalar `mhAgg` on all `n * w` bins. -/
theorem blocksEquiv_symm_mhAggSimd [LinearOrder α] {n w : ℕ} (s₁ s₂ : Fin (n * w) → WithTop α) :
    Cslib.BitString.blocksEquiv.symm
        (mhAggSimd (Cslib.BitString.blocksEquiv s₁) (Cslib.BitString.blocksEquiv s₂)) =
      mhAgg s₁ s₂ := by
  apply Cslib.BitString.blocksEquiv.injective
  rw [Equiv.apply_symm_apply]
  funext blk lane
  simp only [Cslib.BitString.blocksEquiv_apply, Cslib.BitString.block_apply, mhAggSimd, mhAgg]

/-- SIMD vectorized intersection yields the exact same `jaccardRatio` as scalar intersection for
any lane width `w` (including 4-lane SSE2, 8-lane AVX2, and 16-lane AVX-512). -/
theorem jaccardRatio_simd {n w : ℕ} (s₁ s₂ : Fin (n * w) → WithTop α) :
    jaccardRatio
        (Cslib.BitString.blocksEquiv.symm
          (mhInterSimd (Cslib.BitString.blocksEquiv s₁) (Cslib.BitString.blocksEquiv s₂))) =
      jaccardRatio (mhInterSig s₁ s₂) := by
  rw [blocksEquiv_symm_mhInterSimd]

end BitmaskAndSimd

section MultilevelBroder

variable {ι α : Type*} [LinearOrder α]

/-- A finite set whose MinHash equals `σ s` contains `s`. -/
private theorem mem_of_minHash_eq_coe {σ : Equiv.Perm α} {B : Finset α} {s : α}
    (h : Cslib.Probability.minHash σ B = (σ s : WithTop α)) : s ∈ B := by
  have hB0 : B.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 =>
    WithTop.top_ne_coe ((h0 ▸ Cslib.Probability.minHash_empty σ).symm.trans h)
  obtain ⟨t, ht, hbt⟩ := Finset.exists_mem_eq_inf B hB0 fun b => (σ b : WithTop α)
  rwa [← σ.injective (WithTop.coe_injective (hbt.symm.trans h))]

/-- Permutations under which `s` attains the least rank in `U`. -/
private def argminSet [Fintype α] (U : Finset α) (s : α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ => ∀ a ∈ U, σ s ≤ σ a

private theorem exists_mem_argminSet [Fintype α] (U : Finset α) (hU : U.Nonempty)
    (σ : Equiv.Perm α) : ∃ s ∈ U, σ ∈ argminSet U s :=
  let ⟨s, hs, hmin⟩ := U.exists_min_image σ hU
  ⟨s, hs, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin⟩⟩

private theorem argminSet_disjoint [Fintype α] {U : Finset α} {s t : α}
    (hs : s ∈ U) (ht : t ∈ U) (hst : s ≠ t) :
    Disjoint (argminSet U s) (argminSet U t) :=
  Finset.disjoint_left.2 fun σ h₁ h₂ =>
    hst <| σ.injective <| le_antisymm ((Finset.mem_filter.1 h₁).2 t ht)
      ((Finset.mem_filter.1 h₂).2 s hs)

private theorem card_argminSet_eq [Fintype α] {U : Finset α} {s t : α}
    (hs : s ∈ U) (ht : t ∈ U) :
    (argminSet U s).card = (argminSet U t).card := by
  classical
  have step {u v : α} (hu : u ∈ U) (hv : v ∈ U) {σ : Equiv.Perm α} (hσ : σ ∈ argminSet U u) :
      σ * Equiv.swap u v ∈ argminSet U v := by
    simp only [argminSet, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.swap_apply_right] at hσ ⊢
    intro a ha
    rcases eq_or_ne a u with rfl | hau
    · rw [Equiv.swap_apply_left]
      exact hσ v hv
    rcases eq_or_ne a v with rfl | hav
    · rw [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
      exact hσ a ha
  exact Finset.card_bij' (fun σ _ => σ * Equiv.swap s t) (fun σ _ => σ * Equiv.swap s t)
    (fun _ hσ => step hs ht hσ) (fun _ hσ => Equiv.swap_comm s t ▸ step ht hs hσ)
    (fun σ _ => by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun σ _ => by rw [mul_assoc, Equiv.swap_mul_self, mul_one])

private theorem card_mul_card_argminSet [Fintype α] {U : Finset α} {s : α} (hs : s ∈ U) :
    U.card * (argminSet U s).card = Fintype.card (Equiv.Perm α) := by
  have hcover : (Finset.univ : Finset (Equiv.Perm α)) = U.biUnion (argminSet U) := by
    ext σ
    simpa using exists_mem_argminSet U ⟨s, hs⟩ σ
  rw [← Finset.card_univ, hcover,
    Finset.card_biUnion fun _ ht _ hu htu => argminSet_disjoint ht hu htu,
    Finset.sum_congr rfl fun _ ht => card_argminSet_eq ht hs, Finset.sum_const, smul_eq_mul]

/-- Key combinatorial equivalence for multilevel MinHash: when `s` has the least rank under `σ`
in `⋃_{i ∈ I} Sᵢ`, the intermediate intersection signature is matched (`≠ ⊤`) if and only if
`s ∈ ⋂_{i ∈ I} Sᵢ`. -/
private theorem mhInterFamilyBin_ne_top_iff_mem_inf' [Fintype α] {I : Finset ι} (hI : I.Nonempty)
    {S : ι → Finset α} {σ : Equiv.Perm α} {s : α}
    (hs : s ∈ I.biUnion S) (hσ : σ ∈ argminSet (I.biUnion S) s) :
    mhInterFamilyBin I hI (fun i => Cslib.Probability.minHash σ (S i)) ≠ ⊤ ↔
      s ∈ I.inf' hI S := by
  simp only [argminSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rw [mhInterFamilyBin_ne_top_iff, Finset.mem_inf']
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i₀, hi₀, hsi₀⟩ := Finset.mem_biUnion.1 hs
    have hmin₀ : Cslib.Probability.minHash σ (S i₀) = (σ s : WithTop α) :=
      Cslib.Probability.minHash_eq_of_isMin hsi₀ fun x hx =>
        hσ x (Finset.mem_biUnion.2 ⟨i₀, hi₀, hx⟩)
    have haeq : (a : WithTop α) = (σ s : WithTop α) := (ha i₀ hi₀).symm.trans hmin₀
    intro i hi
    exact mem_of_minHash_eq_coe ((ha i hi).trans haeq)
  · intro hinf
    refine ⟨σ s, fun i hi => ?_⟩
    exact Cslib.Probability.minHash_eq_of_isMin (hinf i hi) fun x hx =>
      hσ x (Finset.mem_biUnion.2 ⟨i, hi, hx⟩)

/-- **Multilevel Broder Theorem**: for any nonempty finite family `S` of targeting sets with
nonempty union, the probability under a uniformly random permutation `σ` that the multilevel
intermediate intersection signature `mhInterFamilyBin` is matched (`≠ ⊤`) equals the exact
multi-set Jaccard similarity `multiJaccard I hI S = |⋂ Sᵢ| / |⋃ Sᵢ|`. -/
theorem prob_mhInterFamilyBin_ne_top [Fintype α] {I : Finset ι} (hI : I.Nonempty)
    (S : ι → Finset α) (hU : (I.biUnion S).Nonempty) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)).toOuterMeasure
      {σ : Equiv.Perm α |
        mhInterFamilyBin I hI (fun i => Cslib.Probability.minHash σ (S i)) ≠ ⊤}).toReal =
      (multiJaccard I hI S : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    multiJaccard_eq_div hI hU]
  obtain ⟨s, hs⟩ := hU
  have hcoll :
      Finset.univ.filter
        (· ∈ {σ : Equiv.Perm α |
          mhInterFamilyBin I hI (fun i => Cslib.Probability.minHash σ (S i)) ≠ ⊤}) =
        (I.inf' hI S).biUnion (argminSet (I.biUnion S)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_biUnion]
    obtain ⟨t, ht, hσ⟩ := exists_mem_argminSet (I.biUnion S) ⟨s, hs⟩ σ
    rw [mhInterFamilyBin_ne_top_iff_mem_inf' hI ht hσ]
    exact ⟨fun h => ⟨t, h, hσ⟩, fun ⟨u, hu, hσu⟩ => by_contra fun htu =>
      Finset.disjoint_left.1 (argminSet_disjoint (inf'_subset_biUnion hI S hu) ht
        fun h => htu (h ▸ hu)) hσu hσ⟩
  have htot := card_mul_card_argminSet hs
  have hpos : ((argminSet (I.biUnion S) s).card : ℝ) ≠ 0 := by
    rintro h0
    rw [Nat.cast_eq_zero.1 h0, mul_zero] at htot
    exact Fintype.card_ne_zero htot.symm
  rw [hcoll,
    Finset.card_biUnion fun _ ht _ hu htu =>
      argminSet_disjoint (inf'_subset_biUnion hI S ht) (inf'_subset_biUnion hI S hu) htu,
    Finset.sum_congr rfl fun _ ht => card_argminSet_eq (inf'_subset_biUnion hI S ht) hs,
    Finset.sum_const, smul_eq_mul, ← htot]
  push_cast
  exact mul_div_mul_right _ _ hpos

/-- **Arbitrary Multilevel Tree Exactness**: evaluating any `InterTree (Finset α)` of targeting
sets by applying `minHash σ` at leaves and `mhInterBin` at internal nodes yields match probability
exactly equal to `multiJaccard` of the tree's leaves. -/
theorem prob_evalInterTree_ne_top [Fintype α] (t : InterTree (Finset α))
    (hU : (t.leaves.toFinset.biUnion id).Nonempty) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)).toOuterMeasure
      {σ : Equiv.Perm α | (t.map (Cslib.Probability.minHash σ)).evalBin ≠ ⊤}).toReal =
      (multiJaccard t.leaves.toFinset
        ((List.toFinset_nonempty_iff t.leaves).2 t.leaves_ne_nil) id : ℝ) := by
  have hneLeaves : t.leaves.toFinset.Nonempty :=
    (List.toFinset_nonempty_iff t.leaves).2 t.leaves_ne_nil
  have heq : ∀ σ : Equiv.Perm α,
      (t.map (Cslib.Probability.minHash σ)).evalBin ≠ ⊤ ↔
      mhInterFamilyBin t.leaves.toFinset hneLeaves
        (fun A => Cslib.Probability.minHash σ A) ≠ ⊤ := by
    intro σ
    rw [mhInterFamilyBin_ne_top_iff]
    constructor
    · intro hne
      cases hval : (t.map (Cslib.Probability.minHash σ)).evalBin with
      | top => exact (hne hval).elim
      | coe a =>
        refine ⟨a, fun A hA => ?_⟩
        have hmem : Cslib.Probability.minHash σ A ∈
            (t.map (Cslib.Probability.minHash σ)).leaves := by
          rw [InterTree.leaves_map]
          exact List.mem_map_of_mem (List.mem_toFinset.1 hA)
        exact ((t.map (Cslib.Probability.minHash σ)).evalBin_eq_coe_iff a).1 hval _ hmem
    · rintro ⟨a, ha⟩
      have htree : (t.map (Cslib.Probability.minHash σ)).evalBin = (a : WithTop α) := by
        refine ((t.map (Cslib.Probability.minHash σ)).evalBin_eq_coe_iff a).2 ?_
        intro x hx
        rw [InterTree.leaves_map, List.mem_map] at hx
        obtain ⟨A, hA, rfl⟩ := hx
        exact ha A (List.mem_toFinset.2 hA)
      rw [htree]
      exact WithTop.coe_ne_top
  have hset :
      {σ : Equiv.Perm α | (t.map (Cslib.Probability.minHash σ)).evalBin ≠ ⊤} =
      {σ : Equiv.Perm α |
        mhInterFamilyBin t.leaves.toFinset hneLeaves
          (fun A => Cslib.Probability.minHash σ A) ≠ ⊤} := by
    ext σ
    exact heq σ
  rw [hset]
  exact prob_mhInterFamilyBin_ne_top hneLeaves id hU

/-- **Arbitrary CNF Multilevel Aggregation Exactness**: aggregating base cuboids within each
targeting dimension `i ∈ I` via exact union `mhAgg` (`I_i.inf`) and then intersecting across
dimensions via multilevel `mhInterFamilyBin` has match probability exactly equal to the multi-set
Jaccard similarity of the unioned dimensions `D i = (F i).biUnion id`. -/
theorem prob_cnf_multilevel_ne_top [Fintype α] {I : Finset ι} (hI : I.Nonempty)
    (F : ι → Finset (Finset α))
    (hU : (I.biUnion (fun i => (F i).biUnion id)).Nonempty) :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm α)).toOuterMeasure
      {σ : Equiv.Perm α |
        mhInterFamilyBin I hI
          (fun i => (F i).inf (fun B => Cslib.Probability.minHash σ B)) ≠ ⊤}).toReal =
      (multiJaccard I hI (fun i => (F i).biUnion id) : ℝ) := by
  have hset :
      {σ : Equiv.Perm α |
        mhInterFamilyBin I hI
          (fun i => (F i).inf (fun B => Cslib.Probability.minHash σ B)) ≠ ⊤} =
      {σ : Equiv.Perm α |
        mhInterFamilyBin I hI
          (fun i => Cslib.Probability.minHash σ ((F i).biUnion id)) ≠ ⊤} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    have hfun : (fun i => (F i).inf (fun B => Cslib.Probability.minHash σ B)) =
        (fun i => Cslib.Probability.minHash σ ((F i).biUnion id)) := by
      funext i
      exact (minHash_biUnion σ (F i) id).symm
    rw [hfun]
  rw [hset]
  exact prob_mhInterFamilyBin_ne_top hI (fun i => (F i).biUnion id) hU

end MultilevelBroder

section UnionOfIntersectionsBias

/-- Unioning two intermediate intersection signatures via pointwise `min` (`mhAgg`) does **not**
in general equal the MinHash signature of the union of the intersections `(A₁ ∩ A₂) ∪ (B₁ ∩ B₂)`:
on `Fin 4` with `A₁ = {0, 1}`, `A₂ = {1, 2}`, `B₁ = B₂ = {3}`, and `σ = Equiv.swap 2 3`, the
intermediate union yields `2` whereas `minHash σ ((A₁ ∩ A₂) ∪ (B₁ ∩ B₂)) = 1`. -/
theorem mhAgg_mhInterBin_ne_minHash_union_inter :
    min (mhInterBin
            (Cslib.Probability.minHash (Equiv.swap (2 : Fin 4) 3) ({0, 1} : Finset (Fin 4)))
            (Cslib.Probability.minHash (Equiv.swap (2 : Fin 4) 3) ({1, 2} : Finset (Fin 4))))
        (mhInterBin
            (Cslib.Probability.minHash (Equiv.swap (2 : Fin 4) 3) ({3} : Finset (Fin 4)))
            (Cslib.Probability.minHash (Equiv.swap (2 : Fin 4) 3) ({3} : Finset (Fin 4)))) ≠
      Cslib.Probability.minHash (Equiv.swap (2 : Fin 4) 3)
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3})) := by
  decide

/-- Exact collision-probability bias on a union of intermediate intersection signatures:
for `A₁ = {0, 1}`, `A₂ = {1, 2}`, `B₁ = B₂ = {3}`, and placement `P = {3}` on `Fin 4`,
intersecting `minHash σ P` with the pointwise-min union of intermediate signatures
`S₁ = mhInterBin (minHash σ A₁) (minHash σ A₂)` and `S₂ = mhInterBin (minHash σ B₁) (minHash σ B₂)`
matches with exact probability `3 / 4`, which differs from both the pairwise Jaccard similarity
`J(P, (A₁ ∩ A₂) ∪ (B₁ ∩ B₂)) = 1 / 2` and the universe-normalized ratio
`|P ∩ ((A₁ ∩ A₂) ∪ (B₁ ∩ B₂))| / |P ∪ A₁ ∪ A₂ ∪ B₁ ∪ B₂| = 1 / 4`. -/
theorem union_of_inter_intermediate_prob_eq_three_fourths :
    ((Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 4))).toOuterMeasure
      {σ : Equiv.Perm (Fin 4) |
        mhInterBin (Cslib.Probability.minHash σ ({3} : Finset (Fin 4)))
          (min
            (mhInterBin (Cslib.Probability.minHash σ ({0, 1} : Finset (Fin 4)))
              (Cslib.Probability.minHash σ ({1, 2} : Finset (Fin 4))))
            (mhInterBin (Cslib.Probability.minHash σ ({3} : Finset (Fin 4)))
              (Cslib.Probability.minHash σ ({3} : Finset (Fin 4)))))
          ≠ ⊤}).toReal = (3 : ℝ) / 4 ∧
      (Cslib.Probability.jaccard ({3} : Finset (Fin 4))
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3})) : ℝ) = 1 / 2 ∧
      ((({3} : Finset (Fin 4)) ∩
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3}))).card : ℝ) /
        ((({3} : Finset (Fin 4)) ∪ {0, 1} ∪ {1, 2} ∪ {3} ∪ {3}).card : ℝ) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hnum : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
        σ ∈ {σ : Equiv.Perm (Fin 4) |
          mhInterBin (Cslib.Probability.minHash σ ({3} : Finset (Fin 4)))
            (min
              (mhInterBin (Cslib.Probability.minHash σ ({0, 1} : Finset (Fin 4)))
                (Cslib.Probability.minHash σ ({1, 2} : Finset (Fin 4))))
              (mhInterBin (Cslib.Probability.minHash σ ({3} : Finset (Fin 4)))
                (Cslib.Probability.minHash σ ({3} : Finset (Fin 4))))) ≠ ⊤}).card = 18 := by
      simp only [Set.mem_ofPred_eq]
      decide
    have hden : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    rw [hnum, hden]
    norm_num
  · have hcard1 : (({3} : Finset (Fin 4)) ∩
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3}))).card = 1 := by
      decide
    have hcard2 : (({3} : Finset (Fin 4)) ∪
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3}))).card = 2 := by
      decide
    have hJ : Cslib.Probability.jaccard ({3} : Finset (Fin 4))
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3})) = 1 / 2 := by
      rw [Cslib.Probability.jaccard_eq_div ⟨3, by decide⟩, hcard1, hcard2]
      norm_num
    rw [hJ]
    norm_num
  · have h1 : (({3} : Finset (Fin 4)) ∩
        ((({0, 1} : Finset (Fin 4)) ∩ {1, 2}) ∪ (({3} : Finset (Fin 4)) ∩ {3}))).card = 1 := by
      decide
    have h2 : (({3} : Finset (Fin 4)) ∪ {0, 1} ∪ {1, 2} ∪ {3} ∪ {3}).card = 4 := by decide
    rw [h1, h2]
    norm_num

end UnionOfIntersectionsBias

end Papers.arxiv_2502_14785

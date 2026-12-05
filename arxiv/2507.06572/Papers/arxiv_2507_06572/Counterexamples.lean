module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
   Chakraborty, Sujit Kumar Sardar, "On Union of Regular Near-rings", arXiv:2507.06572,
   https://arxiv.org/abs/2507.06572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06572.MainTheorems

/-!
# Counterexamples and Non-Degenerate Positive Witness (`arXiv:2507.06572`)

This module provides:
1. The finite two-element seminearring `LeftZeroBool` (`section Counterexamples`), together with
   formal disproofs (`disproof_theorem_mult_inverse_unamended`,
   `disproof_theorem_mult_inverse_zeroSymm_unamended`, and `disproof_theorem_clifford_unamended`)
   under standard Lean axioms showing that the unamended converse implications in Theorems 2.10,
   2.11, and 2.14 fail when multiplicative idempotents from distinct $\mathcal{H}^+$-classes do
   not commute (`Papers/arxiv_2507_06572/README.md`, `## Formalization Notes` and
   `## Refuted Key Results`).
2. The non-degenerate 4-element two-component seminearring `MeetBoolZMod2` modeling
   $\{0, 1\} \times \mathbb{Z}/2\mathbb{Z}$ (`section NonDegenerateWitness`), establishing
   nontrivial $\mathcal{H}^+$-classes, multiple $\mathcal{H}^+$-classes, non-idempotent addition,
   and simultaneous satisfaction of all hypotheses of Theorems 2.8–2.14 as well as `IsLCR` and
   `IsRCR`.
-/

public section

namespace Papers.arxiv_2507_06572

section Counterexamples

/-- Two-element semilattice $(\{\mathrm{false}, \mathrm{true}\}, \vee)$ equipped with left-zero
multiplication $x * y = x$, providing a counterexample to the unamended converse implications in
Theorems 2.10, 2.11, and 2.14 (see `Papers/arxiv_2507_06572/README.md`,
`## Formalization Notes` and `## Refuted Key Results`). -/
structure LeftZeroBool where
  /-- Underlying boolean value. -/
  val : Bool
  deriving DecidableEq

instance : Add LeftZeroBool where
  add x y := ⟨x.val || y.val⟩

instance : Mul LeftZeroBool where
  mul x _ := x

instance : AddSemigroup LeftZeroBool where
  add_assoc x y z := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;> rfl

instance : Semigroup LeftZeroBool where
  mul_assoc _ _ _ := rfl

instance : RightDistribClass LeftZeroBool where
  right_distrib _ _ _ := rfl

/-- `LeftZeroBool` is both GLCR and GRCR. -/
theorem leftZeroBool_isGLCR_and_isGRCR : IsGLCR LeftZeroBool ∧ IsGRCR LeftZeroBool := by
  have hcr : IsAddCompletelyRegular LeftZeroBool := fun a ↦
    ⟨a, ⟨by rcases a with ⟨_ | _⟩ <;> rfl, rfl⟩⟩
  refine ⟨⟨hcr, fun a ↦ ⟨a, ?_, rfl, ?_⟩⟩, ⟨hcr, fun a ↦ ⟨a, ?_, rfl, ?_⟩⟩⟩ <;>
    (rcases a with ⟨_ | _⟩ <;> rfl)

/-- Addition on `LeftZeroBool` is commutative (making `LeftZeroBool` even a semiring
counterexample). -/
theorem leftZeroBool_add_comm (x y : LeftZeroBool) : x + y = y + x := by
  rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rfl

/-- Multiplication on `LeftZeroBool` distributes on the left over addition. -/
theorem leftZeroBool_left_distrib (x y z : LeftZeroBool) : x * (y + z) = x * y + x * z := by
  rcases x with ⟨_ | _⟩ <;> rfl

/-- Every $\mathcal{H}^+$-class of `LeftZeroBool` is a singleton `{a}`. -/
lemma leftZeroBool_greensHClass_eq_singleton (a : LeftZeroBool) :
    greensHClass a = {a} := by
  ext x
  simp only [mem_greensHClass_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hx_a⟩, ⟨ha_x, _⟩⟩
    rcases a with ⟨_ | _⟩ <;> rcases x with ⟨_ | _⟩
    · rfl
    · rcases hx_a with h | ⟨⟨_ | _⟩, hu⟩
      · cases h
      · cases hu
      · cases hu
    · rcases ha_x with h | ⟨⟨_ | _⟩, hv⟩
      · cases h
      · cases hv
      · cases hv
    · rfl
  · rintro rfl
    exact mem_greensHClass_iff.mp (mem_greensHClass_self x)

/-- Every $\mathcal{H}^+$-class of `LeftZeroBool` is a zero-symmetric Clifford near-ring
(and in particular an inverse near-ring). -/
theorem leftZeroBool_forall_isCliffordNearRing (a : LeftZeroBool) :
    IsZeroSymmetricNearRing (greensHClass a) ∧
      IsCliffordNearRing (greensHClass a) ∧
      IsInverseNearRing (greensHClass a) := by
  rw [leftZeroBool_greensHClass_eq_singleton]
  have ha_add : a + a = a := by rcases a with ⟨_ | _⟩ <;> rfl
  have hnr : IsSubNearRing ({a} : Set LeftZeroBool) :=
    { nonempty := ⟨a, rfl⟩
      add_mem := fun {x y} hx hy ↦ by
        rw [Set.mem_singleton_iff] at hx hy
        rw [hx, hy]
        exact ha_add
      mul_mem := fun {x _} hx _ ↦ hx
      exists_zero := ⟨a, rfl,
        fun x hx ↦ by
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact ⟨ha_add, ha_add⟩,
        fun x hx ↦ by
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact ⟨a, rfl, ha_add, ha_add⟩⟩ }
  have hzs : IsZeroSymmetricNearRing ({a} : Set LeftZeroBool) :=
    ⟨hnr, fun e he _ x hx ↦ by
      rw [Set.mem_singleton_iff] at he hx
      rw [he, hx]
      rfl⟩
  have hcr : IsCompletelyRegularNearRing ({a} : Set LeftZeroBool) :=
    ⟨hnr, fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨a, rfl, rfl, rfl⟩⟩
  have hcliff : IsCliffordNearRing ({a} : Set LeftZeroBool) :=
    ⟨hcr, fun e he f hf _ _ ↦ by
      rw [Set.mem_singleton_iff] at he hf
      rw [he, hf]⟩
  have hinv : IsInverseNearRing ({a} : Set LeftZeroBool) :=
    ⟨⟨hnr, fun x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact ⟨a, rfl, rfl⟩⟩,
      fun e he f hf _ _ ↦ by
        rw [Set.mem_singleton_iff] at he hf
        rw [he, hf]⟩
  exact ⟨hzs, hcliff, hinv⟩

/-- `LeftZeroBool` is not multiplicatively inverse because `⟨false⟩` and `⟨true⟩` are
non-commuting multiplicative idempotents. -/
theorem leftZeroBool_not_isMulInverse : ¬ IsMulInverse LeftZeroBool := by
  intro hinv
  have h := hinv.2 ⟨false⟩ ⟨true⟩ rfl rfl
  exact absurd (congrArg LeftZeroBool.val h) (by decide)

/-- `LeftZeroBool` is not multiplicatively Clifford because `⟨false⟩` and `⟨true⟩` are
non-commuting multiplicative idempotents. -/
theorem leftZeroBool_not_isMulClifford : ¬ IsMulClifford LeftZeroBool := by
  intro hcliff
  have h := hcliff.2 ⟨false⟩ ⟨true⟩ rfl rfl
  exact absurd (congrArg LeftZeroBool.val h) (by decide)

/-- Formal disproof of the unamended converse direction in Theorem 2.10, witnessed by
`LeftZeroBool`. -/
theorem disproof_theorem_mult_inverse_unamended :
    ¬ ∀ (S : Type) [AddSemigroup S] [Semigroup S] [RightDistribClass S],
      [IsGLCR S ∧ IsMulInverse S,
       ∀ a : S, IsInverseNearRing (greensHClass a),
       ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsInverseNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
         ⋃₀ ℱ = Set.univ].TFAE := by
  intro htfae
  have h12 : IsGLCR LeftZeroBool ∧ IsMulInverse LeftZeroBool :=
    ((htfae LeftZeroBool).out 2 1).mp fun a ↦ (leftZeroBool_forall_isCliffordNearRing a).2.2
  exact leftZeroBool_not_isMulInverse h12.2

/-- Formal disproof of the unamended converse direction in Theorem 2.11, witnessed by
`LeftZeroBool`. -/
theorem disproof_theorem_mult_inverse_zeroSymm_unamended :
    ¬ ∀ (S : Type) [AddSemigroup S] [Semigroup S] [RightDistribClass S],
      [(IsGLCR S ∧ IsGRCR S) ∧ IsMulInverse S,
       ∀ a : S, IsZeroSymmetricNearRing (greensHClass a) ∧ IsInverseNearRing (greensHClass a),
       ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N ∧ IsInverseNearRing N) ∧
         ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Set.univ].TFAE := by
  intro htfae
  have h2 : ∀ a : LeftZeroBool,
      IsZeroSymmetricNearRing (greensHClass a) ∧ IsInverseNearRing (greensHClass a) :=
    fun a ↦ ⟨(leftZeroBool_forall_isCliffordNearRing a).1,
      (leftZeroBool_forall_isCliffordNearRing a).2.2⟩
  have h12 : (IsGLCR LeftZeroBool ∧ IsGRCR LeftZeroBool) ∧ IsMulInverse LeftZeroBool :=
    ((htfae LeftZeroBool).out 2 1).mp h2
  exact leftZeroBool_not_isMulInverse h12.2

/-- Formal disproof of the unamended converse direction in Theorem 2.14, witnessed by
`LeftZeroBool`. -/
theorem disproof_theorem_clifford_unamended :
    ¬ ∀ (S : Type) [AddSemigroup S] [Semigroup S] [RightDistribClass S],
      [IsGLCR S ∧ IsMulClifford S,
       (IsGLCR S ∧ IsGRCR S) ∧ IsMulClifford S,
       ∀ a : S, IsCliffordNearRing (greensHClass a),
       ∃ ℱ : Set (Set S), (∀ N ∈ ℱ, IsCliffordNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
         ⋃₀ ℱ = Set.univ].TFAE := by
  intro htfae
  have h12 : IsGLCR LeftZeroBool ∧ IsMulClifford LeftZeroBool :=
    ((htfae LeftZeroBool).out 3 1).mp fun a ↦ (leftZeroBool_forall_isCliffordNearRing a).2.1
  exact leftZeroBool_not_isMulClifford h12.2

end Counterexamples

section NonDegenerateWitness

/-- Non-degenerate 4-element seminearring modeling $\{0, 1\} \times \mathbb{Z}/2\mathbb{Z}$, with
semilattice join $\vee$ and meet $\wedge$ in `fst` and $\mathbb{Z}/2\mathbb{Z}$ addition and
multiplication in `snd`. -/
@[ext]
structure MeetBoolZMod2 where
  /-- First coordinate in the two-element lattice $\{0, 1\}$. -/
  fst : Bool
  /-- Second coordinate in the two-element field $\mathbb{Z}/2\mathbb{Z}$. -/
  snd : Bool
  deriving DecidableEq

instance : Add MeetBoolZMod2 where
  add x y := ⟨x.fst || y.fst, x.snd != y.snd⟩

instance : Mul MeetBoolZMod2 where
  mul x y := ⟨x.fst && y.fst, x.snd && y.snd⟩

instance : AddSemigroup MeetBoolZMod2 where
  add_assoc x y z := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
      rcases z with ⟨_ | _, _ | _⟩ <;> rfl

instance : Semigroup MeetBoolZMod2 where
  mul_assoc x y z := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
      rcases z with ⟨_ | _, _ | _⟩ <;> rfl

instance : RightDistribClass MeetBoolZMod2 where
  right_distrib x y z := by
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
      rcases z with ⟨_ | _, _ | _⟩ <;> rfl

private lemma meetBoolZMod2_mul_comm (x y : MeetBoolZMod2) : x * y = y * x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

private lemma meetBoolZMod2_mul_self (x : MeetBoolZMod2) : x * x = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

private lemma meetBoolZMod2_add_self_add (x : MeetBoolZMod2) : x + x + x = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

private lemma meetBoolZMod2_add_self_mul (x : MeetBoolZMod2) : (x + x) * x = x + x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

private lemma meetBoolZMod2_mul_add_self (x : MeetBoolZMod2) : x * (x + x) = x + x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

private lemma meetBoolZMod2_add_self_mem_greensHClass (a : MeetBoolZMod2) :
    a + a ∈ greensHClass a := by
  rw [mem_greensHClass_iff, greensAddH_iff, greensAddL_iff, greensAddR_iff]
  refine ⟨⟨Or.inr ⟨a, rfl⟩, Or.inr ⟨a,
    (add_assoc a a a).symm.trans (meetBoolZMod2_add_self_add a)⟩⟩,
    ⟨Or.inr ⟨a, rfl⟩, Or.inr ⟨a, meetBoolZMod2_add_self_add a⟩⟩⟩

/-- `MeetBoolZMod2` has nontrivial $\mathcal{H}^+$-classes, multiple $\mathcal{H}^+$-classes,
non-idempotent addition, and nontrivial multiplication. -/
theorem meetBoolZMod2_nontrivial_structure :
    (∃ x y : MeetBoolZMod2, x ≠ y ∧ GreensAddH x y) ∧
    (∃ x y : MeetBoolZMod2, ¬ GreensAddH x y) ∧
    (∃ x : MeetBoolZMod2, x + x ≠ x) ∧
    (∃ x y : MeetBoolZMod2, x * y ≠ ⟨false, false⟩) := by
  refine ⟨⟨⟨false, false⟩, ⟨false, true⟩, by decide, ?_⟩,
    ⟨⟨false, false⟩, ⟨true, false⟩, ?_⟩,
    ⟨⟨false, true⟩, by decide⟩,
    ⟨⟨true, true⟩, ⟨true, true⟩, by decide⟩⟩
  · refine ⟨⟨Or.inr ⟨⟨false, true⟩, rfl⟩, Or.inr ⟨⟨false, true⟩, rfl⟩⟩,
      ⟨Or.inr ⟨⟨false, true⟩, rfl⟩, Or.inr ⟨⟨false, true⟩, rfl⟩⟩⟩
  · rintro ⟨⟨_, h⟩, _⟩
    rcases h with h | ⟨u, hu⟩
    · cases h
    · rcases u with ⟨_ | _, _ | _⟩ <;> cases hu

/-- `MeetBoolZMod2` simultaneously satisfies `IsLCR`, `IsRCR`, `IsGLCR`, `IsGRCR`,
`IsMulRegular`, `IsMulInverse`, `IsMulCompletelyRegular`, `IsMulClifford`, and the joint
hypotheses of Theorems 2.8, 2.9, 2.10, 2.11, 2.12, 2.13, and 2.14. -/
theorem meetBoolZMod2_satisfies_all_hypotheses :
    (IsLCR MeetBoolZMod2 ∧ IsRCR MeetBoolZMod2 ∧
      IsGLCR MeetBoolZMod2 ∧ IsGRCR MeetBoolZMod2) ∧
    (IsMulRegular MeetBoolZMod2 ∧ IsMulInverse MeetBoolZMod2 ∧
      IsMulCompletelyRegular MeetBoolZMod2 ∧ IsMulClifford MeetBoolZMod2) ∧
    (∃ hglcr : IsGLCR MeetBoolZMod2, ∀ a : MeetBoolZMod2, ∃ b : MeetBoolZMod2,
      a * b * a = a ∧ b * a * b = b ∧
      (a + glcrInv hglcr a) * b ∈ greensHClass (b * a) ∧
      b * (a + glcrInv hglcr a) ∈ greensHClass (b * a)) ∧
    (∃ h : IsGLCR MeetBoolZMod2 ∧ IsGRCR MeetBoolZMod2, ∀ a : MeetBoolZMod2, ∃ b : MeetBoolZMod2,
      a * b * a = a ∧ b * a * b = b ∧
      (a + glcrInv h.1 a) * b ∈ greensHClass (b * a) ∧
      b * (a + glcrInv h.1 a) ∈ greensHClass (b * a)) ∧
    (IsGLCR MeetBoolZMod2 ∧ IsMulInverse MeetBoolZMod2) ∧
    ((IsGLCR MeetBoolZMod2 ∧ IsGRCR MeetBoolZMod2) ∧ IsMulInverse MeetBoolZMod2) ∧
    (IsGLCR MeetBoolZMod2 ∧ IsMulCompletelyRegular MeetBoolZMod2) ∧
    ((IsGLCR MeetBoolZMod2 ∧ IsGRCR MeetBoolZMod2) ∧ IsMulCompletelyRegular MeetBoolZMod2) ∧
    (IsGLCR MeetBoolZMod2 ∧ IsMulClifford MeetBoolZMod2) ∧
    ((IsGLCR MeetBoolZMod2 ∧ IsGRCR MeetBoolZMod2) ∧ IsMulClifford MeetBoolZMod2) := by
  have hacr : IsAddCompletelyRegular MeetBoolZMod2 := fun a ↦
    ⟨a, meetBoolZMod2_add_self_add a, rfl⟩
  have hglcr : IsGLCR MeetBoolZMod2 :=
    ⟨hacr, fun a ↦ ⟨a, meetBoolZMod2_add_self_add a, rfl, meetBoolZMod2_add_self_mul a⟩⟩
  have hgrcr : IsGRCR MeetBoolZMod2 :=
    ⟨hacr, fun a ↦ ⟨a, meetBoolZMod2_add_self_add a, rfl, meetBoolZMod2_mul_add_self a⟩⟩
  have hlcr : IsLCR MeetBoolZMod2 :=
    ⟨hglcr.1, hglcr.2, fun b e _ ↦ by
      rw [meetBoolZMod2_mul_comm b e]
      exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
  have hrcr : IsRCR MeetBoolZMod2 :=
    ⟨hgrcr.1, hgrcr.2, fun b e _ ↦ by
      rw [meetBoolZMod2_mul_comm b e]
      exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
  have hmreg : IsMulRegular MeetBoolZMod2 := fun a ↦
    ⟨a, by rw [meetBoolZMod2_mul_self, meetBoolZMod2_mul_self]⟩
  have hminv : IsMulInverse MeetBoolZMod2 :=
    ⟨hmreg, fun e f _ _ ↦ meetBoolZMod2_mul_comm e f⟩
  have hmcr : IsMulCompletelyRegular MeetBoolZMod2 := fun a ↦
    ⟨a, by rw [meetBoolZMod2_mul_self, meetBoolZMod2_mul_self], rfl⟩
  have hmcliff : IsMulClifford MeetBoolZMod2 :=
    ⟨hmcr, fun e f _ _ ↦ meetBoolZMod2_mul_comm e f⟩
  have h28 :
      ∃ hglcr : IsGLCR MeetBoolZMod2, ∀ a : MeetBoolZMod2, ∃ b : MeetBoolZMod2,
        a * b * a = a ∧ b * a * b = b ∧
        (a + glcrInv hglcr a) * b ∈ greensHClass (b * a) ∧
        b * (a + glcrInv hglcr a) ∈ greensHClass (b * a) := by
    refine ⟨hglcr, fun a ↦ ?_⟩
    have hinv_eq : glcrInv hglcr a = a :=
      (glcrInv_eq_of_spec hglcr (mem_greensHClass_self a)
        (meetBoolZMod2_add_self_add a) rfl).symm
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · rw [meetBoolZMod2_mul_self, meetBoolZMod2_mul_self]
    · rw [meetBoolZMod2_mul_self, meetBoolZMod2_mul_self]
    · rw [hinv_eq, meetBoolZMod2_add_self_mul, meetBoolZMod2_mul_self]
      exact meetBoolZMod2_add_self_mem_greensHClass a
    · rw [hinv_eq, meetBoolZMod2_mul_add_self, meetBoolZMod2_mul_self]
      exact meetBoolZMod2_add_self_mem_greensHClass a
  have h29 :
      ∃ h : IsGLCR MeetBoolZMod2 ∧ IsGRCR MeetBoolZMod2, ∀ a : MeetBoolZMod2, ∃ b : MeetBoolZMod2,
        a * b * a = a ∧ b * a * b = b ∧
        (a + glcrInv h.1 a) * b ∈ greensHClass (b * a) ∧
        b * (a + glcrInv h.1 a) ∈ greensHClass (b * a) := by
    obtain ⟨hglcr', hA⟩ := h28
    exact ⟨⟨hglcr', hgrcr⟩, hA⟩
  exact ⟨⟨hlcr, hrcr, hglcr, hgrcr⟩, ⟨hmreg, hminv, hmcr, hmcliff⟩, h28, h29,
    ⟨hglcr, hminv⟩, ⟨⟨hglcr, hgrcr⟩, hminv⟩, ⟨hglcr, hmcr⟩, ⟨⟨hglcr, hgrcr⟩, hmcr⟩,
    ⟨hglcr, hmcliff⟩, ⟨⟨hglcr, hgrcr⟩, hmcliff⟩⟩

end NonDegenerateWitness

end Papers.arxiv_2507_06572

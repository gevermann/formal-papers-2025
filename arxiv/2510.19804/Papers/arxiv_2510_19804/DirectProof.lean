module

/- Source paper attribution (adapted work):
   Adapted from: Boris Alexeev and Dustin G. Mixon, "Forbidden Sidon subsets of perfect
   difference sets, featuring a human-assisted proof", arXiv:2510.19804 (v2, 2026-01-16),
   https://arxiv.org/abs/2510.19804. Copyright (c) 2025-2026 Boris Alexeev and Dustin G. Mixon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2510_19804.Defs

import PaperLib.GroupTheory.GroupAction.InvolutiveOrbit.Basic

/-!
# Direct Involution Proof for Prime Perfect Difference Sets

Formalization of Section 3 of Boris Alexeev and Dustin G. Mixon, *Forbidden Sidon subsets of
perfect difference sets, featuring a human-assisted proof* (`arXiv:2510.19804v2`), proving
directly via difference-representation involutions that `{1, 2, 4, 8}` cannot extend to a perfect
difference set modulo `p ^ 2 + p + 1` for any prime `p`, alongside the modulus-`73` sharpness
witnesses (`q = 8`).

## Main declarations

* `Papers.«arxiv-2510.19804».IsAddPerfectDifferenceSet.existsUnique_offDiag_sub_eq_sub`,
  `IsAddPerfectDifferenceSet.diffInvolution`, `IsAddPerfectDifferenceSet.diffInvolutionPartner`,
  `IsAddPerfectDifferenceSet.diffInvolution_ne`, `IsAddPerfectDifferenceSet.diffInvolution_spec`,
  `IsAddPerfectDifferenceSet.diffInvolution_eq_iff`,
  `IsAddPerfectDifferenceSet.involutive_diffInvolution`,
  `IsAddPerfectDifferenceSet.diffInvolution_eq_self_iff`,
  `IsAddPerfectDifferenceSet.exists_ne_diffInvolution_eq_self`:
  difference-representation involution `f_a : B → B` at `a ∉ B` (`\label{section:direct}`).
* `Papers.«arxiv-2510.19804».IsAddPerfectDifferenceSet.two_mul_sub_one_notMem`,
  `IsAddPerfectDifferenceSet.exists_bijective_two_mul_sub_one_partner`,
  `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct`,
  `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct_nat`:
  partner bijection `x ↦ d_x` and prime-modulus non-extension of `{1, 2, 4, 8}` (`\label{1248}`,
  `\label{section:direct}`).
* `Papers.«arxiv-2510.19804».image_intCast_twoPow_seventyThree_eq`,
  `Papers.«arxiv-2510.19804».isPerfectDifferenceSetMod_reducedTwoPow_seventyThree`,
  `Papers.«arxiv-2510.19804».isPerfectDifferenceSetMod_twoPow_seventyThree`,
  `Papers.«arxiv-2510.19804».exists_not_prime_isPerfectDifferenceSetMod_one_two_four_eight_direct`:
  modulus-`73 = 8 ^ 2 + 8 + 1` sharpness witnesses (`\label{section:direct}`).
-/

namespace Papers.arxiv_2510_19804

public section

open scoped Finset

/-! ### Difference-Representation Involution on an Additive Perfect Difference Set -/

section DiffInvolution

variable {G : Type*} [AddCommGroup G] {B : Set G}

/-- Given an additive perfect difference set `B ⊆ G`, an element `a ∉ B`, and `b : B`, there exists
a unique off-diagonal pair `p ∈ B.offDiag` such that `p.1 - p.2 = a - b`. -/
theorem IsAddPerfectDifferenceSet.existsUnique_offDiag_sub_eq_sub
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    ∃! p : G × G, p ∈ B.offDiag ∧ p.1 - p.2 = a - (b : G) :=
  hB.existsUnique_sub_eq (sub_ne_zero.mpr fun h ↦ ha (h ▸ b.2))

/-- For an additive perfect difference set `B ⊆ G` and an external element `a ∉ B`, the
*difference-representation involution* `f_a : B → B` sends `b : B` to the unique `c : B` such that
`c - d = a - b` for some `d ∈ B`. -/
@[expose]
noncomputable def IsAddPerfectDifferenceSet.diffInvolution
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) : B :=
  ⟨(hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose.1,
    (hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose_spec.1.1⟩

/-- Companion element `d : B` in the unique off-diagonal representation
`(hB.diffInvolution ha b : G) - (hB.diffInvolutionPartner ha b : G) = a - b` for `a ∉ B` and
`b : B`. -/
@[expose]
noncomputable def IsAddPerfectDifferenceSet.diffInvolutionPartner
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) : B :=
  ⟨(hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose.2,
    (hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose_spec.1.2.1⟩

/-- Definitional unfolding of `IsAddPerfectDifferenceSet.diffInvolution`. -/
theorem IsAddPerfectDifferenceSet.diffInvolution_def
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    hB.diffInvolution ha b =
      ⟨(hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose.1,
        (hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose_spec.1.1⟩ := rfl

/-- Definitional unfolding of `IsAddPerfectDifferenceSet.diffInvolutionPartner`. -/
theorem IsAddPerfectDifferenceSet.diffInvolutionPartner_def
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    hB.diffInvolutionPartner ha b =
      ⟨(hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose.2,
        (hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose_spec.1.2.1⟩ := rfl

/-- Ambient-group inequality `(hB.diffInvolution ha b : G) ≠ (hB.diffInvolutionPartner ha b : G)`
for `a ∉ B` and `b : B`. -/
theorem IsAddPerfectDifferenceSet.coe_diffInvolution_ne
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    (hB.diffInvolution ha b : G) ≠ (hB.diffInvolutionPartner ha b : G) :=
  (hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose_spec.1.2.2

/-- For every `b : B`, `hB.diffInvolution ha b` and `hB.diffInvolutionPartner ha b` are distinct
elements of `B`. -/
theorem IsAddPerfectDifferenceSet.diffInvolution_ne
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    hB.diffInvolution ha b ≠ hB.diffInvolutionPartner ha b :=
  fun heq ↦ hB.coe_diffInvolution_ne ha b (congrArg Subtype.val heq)

/-- Defining difference identity
`(hB.diffInvolution ha b : G) - (hB.diffInvolutionPartner ha b : G) = a - b` for `a ∉ B` and
`b : B`. -/
@[simp, grind =]
theorem IsAddPerfectDifferenceSet.diffInvolution_spec
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    (hB.diffInvolution ha b : G) - (hB.diffInvolutionPartner ha b : G) = a - (b : G) :=
  (hB.existsUnique_offDiag_sub_eq_sub ha b).exists.choose_spec.2

/-- Joint uniqueness characterization of `(hB.diffInvolution ha b, hB.diffInvolutionPartner ha b)`
by the difference equation `(c : G) - (d : G) = a - (b : G)`. -/
theorem IsAddPerfectDifferenceSet.diffInvolution_eq_and_partner_eq_iff
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) {b c d : B} :
    hB.diffInvolution ha b = c ∧ hB.diffInvolutionPartner ha b = d ↔
      (c : G) - (d : G) = a - (b : G) := by
  refine ⟨fun ⟨hc, hd⟩ ↦ hc ▸ hd ▸ hB.diffInvolution_spec ha b, fun hcd ↦ ?_⟩
  have hab0 : a - (b : G) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (h ▸ b.2)
  have hne : (c : G) ≠ (d : G) := sub_ne_zero.mp (hcd.trans_ne hab0)
  have hp₁ : ((hB.diffInvolution ha b : G), (hB.diffInvolutionPartner ha b : G)) ∈ B.offDiag :=
    ⟨(hB.diffInvolution ha b).2, (hB.diffInvolutionPartner ha b).2, hB.coe_diffInvolution_ne ha b⟩
  have hp₂ : ((c : G), (d : G)) ∈ B.offDiag := ⟨c.2, d.2, hne⟩
  have huniq := (hB.existsUnique_offDiag_sub_eq_sub ha b).unique
    ⟨hp₁, hB.diffInvolution_spec ha b⟩ ⟨hp₂, hcd⟩
  exact ⟨Subtype.ext (congrArg Prod.fst huniq), Subtype.ext (congrArg Prod.snd huniq)⟩

/-- Uniqueness characterization of `hB.diffInvolution ha`: for `b, c : B`,
`hB.diffInvolution ha b = c` if and only if `(c : G) - d = a - (b : G)` for some `d ∈ B`. -/
theorem IsAddPerfectDifferenceSet.diffInvolution_eq_iff
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) {b c : B} :
    hB.diffInvolution ha b = c ↔ ∃ d ∈ B, (c : G) - d = a - (b : G) := by
  refine ⟨fun hc ↦ ⟨(hB.diffInvolutionPartner ha b : G), (hB.diffInvolutionPartner ha b).2,
    hc ▸ hB.diffInvolution_spec ha b⟩, ?_⟩
  rintro ⟨d, hdB, hcd⟩
  exact ((hB.diffInvolution_eq_and_partner_eq_iff ha (d := ⟨d, hdB⟩)).mpr hcd).1

private lemma IsAddPerfectDifferenceSet.sub_partner_eq_sub_diffInvolution
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    (b : G) - (hB.diffInvolutionPartner ha b : G) = a - (hB.diffInvolution ha b : G) := by
  rw [sub_eq_iff_eq_add.mp (hB.diffInvolution_spec ha b)]; abel

/-- For every external element `a ∉ B`, `hB.diffInvolution ha : B → B` is an involution:
if `c - d = a - b`, then `b - d = a - c`. -/
theorem IsAddPerfectDifferenceSet.involutive_diffInvolution
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) :
    Function.Involutive (hB.diffInvolution ha) := by
  intro b
  rw [hB.diffInvolution_eq_iff ha]
  exact ⟨(hB.diffInvolutionPartner ha b : G), (hB.diffInvolutionPartner ha b).2,
    hB.sub_partner_eq_sub_diffInvolution ha b⟩

/-- Applying `hB.diffInvolution ha` twice returns `b`. -/
@[simp, grind =]
theorem IsAddPerfectDifferenceSet.diffInvolution_diffInvolution
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    hB.diffInvolution ha (hB.diffInvolution ha b) = b :=
  hB.involutive_diffInvolution ha b

/-- `hB.diffInvolutionPartner ha` is constant across each `hB.diffInvolution ha` orbit. -/
@[simp, grind =]
theorem IsAddPerfectDifferenceSet.diffInvolutionPartner_diffInvolution
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) (b : B) :
    hB.diffInvolutionPartner ha (hB.diffInvolution ha b) = hB.diffInvolutionPartner ha b :=
  ((hB.diffInvolution_eq_and_partner_eq_iff ha
    (b := hB.diffInvolution ha b) (c := b) (d := hB.diffInvolutionPartner ha b)).mpr
      (hB.sub_partner_eq_sub_diffInvolution ha b)).2

/-- Fixed-point characterization of `hB.diffInvolution ha`: an element `b : B` satisfies
`hB.diffInvolution ha b = b` if and only if `(2 : ℤ) • (b : G) = a + d` for some `d ∈ B`. -/
theorem IsAddPerfectDifferenceSet.diffInvolution_eq_self_iff
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) {b : B} :
    hB.diffInvolution ha b = b ↔ ∃ d ∈ B, (2 : ℤ) • (b : G) = a + d := by
  rw [hB.diffInvolution_eq_iff ha]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  rw [two_zsmul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (b : G) + (b : G) = ((b : G) - d) + (b : G) + d := by abel
      _ = (a - (b : G)) + (b : G) + d := by rw [h]
      _ = a + d := by abel
  · calc (b : G) - d = ((b : G) + (b : G)) - (b : G) - d := by abel
      _ = (a + d) - (b : G) - d := by rw [h]
      _ = a - (b : G) := by abel

/-- Additive form of `IsAddPerfectDifferenceSet.diffInvolution_eq_self_iff`:
`hB.diffInvolution ha b = b ↔ ∃ d ∈ B, (b : G) + (b : G) = a + d`. -/
theorem IsAddPerfectDifferenceSet.diffInvolution_eq_self_iff_add_self
    (hB : IsAddPerfectDifferenceSet B) {a : G} (ha : a ∉ B) {b : B} :
    hB.diffInvolution ha b = b ↔ ∃ d ∈ B, (b : G) + (b : G) = a + d := by
  simp_rw [hB.diffInvolution_eq_self_iff ha, two_zsmul]

/-- On a finite additive perfect difference set `B ⊆ G` of even cardinality, if `b₀ : B` is a fixed
point of `hB.diffInvolution ha` (`a ∉ B`), then `hB.diffInvolution ha` admits a second fixed point
`b ≠ b₀`. -/
theorem IsAddPerfectDifferenceSet.exists_ne_diffInvolution_eq_self [Finite B]
    (hB : IsAddPerfectDifferenceSet B) (heven : Even (Nat.card B))
    {a : G} (ha : a ∉ B) {b₀ : B} (hb₀ : hB.diffInvolution ha b₀ = b₀) :
    ∃ b : B, b ≠ b₀ ∧ hB.diffInvolution ha b = b := by
  have hτ := hB.involutive_diffInvolution ha
  have hcard := hτ.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  rw [hτ.achiralCount_def] at hcard
  by_contra! hall
  have h1 : Nat.card {b : B // Function.IsAchiral (hB.diffInvolution ha) b} = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨⟨b₀, Function.isAchiral_iff.mpr hb₀⟩, fun z ↦
      Subtype.ext (by_contra fun hne ↦ hall z.1 hne (Function.isAchiral_iff.mp z.2))⟩
  obtain ⟨k, hk⟩ := heven
  omega

end DiffInvolution

/-! ### Partner Bijection `x ↦ d_x` on Commutative Rings -/

section CommRingBijection

variable {R : Type*} [CommRing R] {C : Set R}

/-- In an additive perfect difference set `C` of a commutative ring `R` containing `2`, every
element `x ∈ C` with `x ≠ 2` satisfies `2 * (x - 1) ∉ C` (otherwise `x - 2 = 2 * (x - 1) - x`
would give two distinct off-diagonal representations of `x - 2`). -/
theorem IsAddPerfectDifferenceSet.two_mul_sub_one_notMem
    (hC : IsAddPerfectDifferenceSet C) (h2C : (2 : R) ∈ C) {x : R} (hxC : x ∈ C) (hx2 : x ≠ 2) :
    2 * (x - 1) ∉ C := by
  intro haC
  have hsub : x - 2 = 2 * (x - 1) - x := by ring
  have hax : 2 * (x - 1) ≠ x := sub_ne_zero.mp (hsub.symm.trans_ne (sub_ne_zero.mpr hx2))
  have hp₁ : (x, (2 : R)) ∈ C.offDiag := ⟨hxC, h2C, hx2⟩
  have hp₂ : (2 * (x - 1), x) ∈ C.offDiag := ⟨haC, hxC, hax⟩
  have hinj := (isAddPerfectDifferenceSet_iff.mp hC).injOn hp₁ hp₂ hsub
  exact hx2 (congrArg Prod.snd hinj).symm

/-- Core Section 3 bijection on a finite additive perfect difference set `C` of even cardinality in
a commutative ring `R` with `IsUnit (2 : R)` and `2 ∈ C`: there exist maps `b, d : C → C` such that
`d` is bijective, `2 * b x = 2 * (x - 1) + d x` for all `x : C`, and `b x ≠ x` whenever
`(x : R) ≠ 2`. -/
theorem IsAddPerfectDifferenceSet.exists_bijective_two_mul_sub_one_partner [Finite C]
    (hC : IsAddPerfectDifferenceSet C) (heven : Even (Nat.card C))
    (h2u : IsUnit (2 : R)) (h2C : (2 : R) ∈ C) :
    ∃ b d : C → C,
      Function.Bijective d ∧
      (∀ x : C, 2 * (b x : R) = 2 * ((x : R) - 1) + (d x : R)) ∧
      (∀ x : C, (x : R) ≠ 2 → b x ≠ x) := by
  classical
  have hex : ∀ x : C, ∃ p : C × C,
      2 * (p.1 : R) = 2 * ((x : R) - 1) + (p.2 : R) ∧ ((x : R) ≠ 2 → p.1 ≠ x) := by
    intro x
    by_cases hx2 : (x : R) = 2
    · exact ⟨(x, x), by rw [hx2]; ring, fun hne ↦ (hne hx2).elim⟩
    · let a : R := 2 * ((x : R) - 1)
      have ha : a ∉ C := hC.two_mul_sub_one_notMem h2C x.2 hx2
      have hx_fix : hC.diffInvolution ha x = x :=
        (hC.diffInvolution_eq_self_iff_add_self ha).mpr ⟨2, h2C, by dsimp [a]; ring⟩
      obtain ⟨bx, hbx_ne, hbx_fix⟩ := hC.exists_ne_diffInvolution_eq_self heven ha hx_fix
      obtain ⟨dx, hdxC, hbd⟩ := (hC.diffInvolution_eq_self_iff_add_self ha).mp hbx_fix
      exact ⟨(bx, ⟨dx, hdxC⟩), by rw [← two_mul] at hbd; exact hbd, fun _ ↦ hbx_ne⟩
  let b : C → C := fun x ↦ (hex x).choose.1
  let d : C → C := fun x ↦ (hex x).choose.2
  have hbd : ∀ x : C, 2 * (b x : R) = 2 * ((x : R) - 1) + (d x : R) := fun x ↦ (hex x).choose_spec.1
  have hne : ∀ x : C, (x : R) ≠ 2 → b x ≠ x := fun x ↦ (hex x).choose_spec.2
  have hd_inj : Function.Injective d := by
    intro x₁ x₂ hd_eq
    by_contra hx_ne
    have hval_ne : (x₁ : R) ≠ (x₂ : R) := fun h ↦ hx_ne (Subtype.ext h)
    have hd_val : (d x₁ : R) = (d x₂ : R) := congrArg Subtype.val hd_eq
    have hmul2 : 2 * ((b x₁ : R) - (b x₂ : R)) = 2 * ((x₁ : R) - (x₂ : R)) := by
      have h1 := hbd x₁
      rw [hd_val] at h1
      linear_combination h1 - hbd x₂
    have hsub_eq : (b x₁ : R) - (b x₂ : R) = (x₁ : R) - (x₂ : R) := h2u.mul_right_inj.mp hmul2
    have hb_ne : (b x₁ : R) ≠ (b x₂ : R) :=
      sub_ne_zero.mp (hsub_eq.trans_ne (sub_ne_zero.mpr hval_ne))
    have hp₁ : ((b x₁ : R), (b x₂ : R)) ∈ C.offDiag := ⟨(b x₁).2, (b x₂).2, hb_ne⟩
    have hp₂ : ((x₁ : R), (x₂ : R)) ∈ C.offDiag := ⟨x₁.2, x₂.2, hval_ne⟩
    have hpair := (isAddPerfectDifferenceSet_iff.mp hC).injOn hp₁ hp₂ hsub_eq
    have hx₁_eq : (x₁ : R) = 2 := by_contra fun h ↦ hne x₁ h (Subtype.ext (congrArg Prod.fst hpair))
    have hx₂_eq : (x₂ : R) = 2 := by_contra fun h ↦ hne x₂ h (Subtype.ext (congrArg Prod.snd hpair))
    exact hval_ne (hx₁_eq.trans hx₂_eq.symm)
  exact ⟨b, d, Finite.injective_iff_bijective.mp hd_inj, hbd, hne⟩

end CommRingBijection

/-! ### Direct Solution to Erdős's `$1000` Prime Extension Problem -/

private lemma isPerfectDifferenceSetMod_iff_injOn_and_image {B : Set ℤ} {v : ℕ} :
    IsPerfectDifferenceSetMod B v ↔
      B.InjOn (Int.cast : ℤ → ZMod v) ∧
        IsAddPerfectDifferenceSet ((Int.cast : ℤ → ZMod v) '' B) := by
  let f : ℤ → ZMod v := Int.cast
  refine ⟨fun hB ↦ ⟨hB.injOn_intCast, ?_⟩, fun ⟨hinj, hC⟩ ↦ ?_⟩
  · have hmemB : ∀ {a b : ℤ}, a ∈ B → b ∈ B → f a ≠ f b → (a, b) ∈ B.offDiag :=
      fun ha hb hne ↦ ⟨ha, hb, fun h ↦ hne (congrArg f h)⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩
      exact hB.mapsTo (hmemB ha hb hne)
    · rintro ⟨x₁, y₁⟩ ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, rfl⟩, hne₁⟩
        ⟨x₂, y₂⟩ ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, rfl⟩, hne₂⟩ hsub
      have hp := hB.injOn (hmemB ha₁ hb₁ hne₁) (hmemB ha₂ hb₂ hne₂) hsub
      exact Prod.ext (congrArg f (congrArg Prod.fst hp)) (congrArg f (congrArg Prod.snd hp))
    · intro d hd
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hsub⟩ := hB.surjOn hd
      exact ⟨(f a, f b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h ↦ hab (hB.injOn_intCast ha hb h)⟩, hsub⟩
  · have hmemC : ∀ {x y : ℤ}, x ∈ B → y ∈ B → x ≠ y → (f x, f y) ∈ (f '' B).offDiag :=
      fun {x y} hx hy hxy ↦ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h ↦ hxy (hinj hx hy h)⟩
    refine ⟨fun ⟨a, b⟩ ⟨ha, hb, hab⟩ ↦ hC.mapsTo (hmemC ha hb hab), ?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁, hab₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂, hab₂⟩ hsub
      have hp := hC.injOn (hmemC ha₁ hb₁ hab₁) (hmemC ha₂ hb₂ hab₂) hsub
      exact Prod.ext (hinj ha₁ ha₂ (congrArg Prod.fst hp)) (hinj hb₁ hb₂ (congrArg Prod.snd hp))
    · intro d hd
      obtain ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩, hsub⟩ := hC.surjOn hd
      exact ⟨(a, b), ⟨ha, hb, fun h ↦ hne (congrArg f h)⟩, hsub⟩

private lemma isUnit_two_zmod_sq_add_add_one (n : ℕ) :
    IsUnit (2 : ZMod (n ^ 2 + n + 1)) := by
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
  have hv : n ^ 2 + n + 1 = 2 * m + 1 := by nlinarith
  refine IsUnit.of_mul_eq_one ((m + 1 : ℕ) : ZMod (n ^ 2 + n + 1)) ?_
  calc (2 : ZMod (n ^ 2 + n + 1)) * ((m + 1 : ℕ) : ZMod (n ^ 2 + n + 1))
    _ = ((n ^ 2 + n + 1 : ℕ) : ZMod (n ^ 2 + n + 1)) + 1 := by rw [hv]; push_cast; ring
    _ = 1 := by simp

private lemma natCast_zmod_ne_of_lt {v a b : ℕ} (ha : a < v) (hb : b < v)
    (hne : a ≠ b) : (a : ZMod v) ≠ (b : ZMod v) :=
  fun h ↦ hne (by
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h)

/-- Direct involution-bijection proof that the four-element Mian–Chowla prefix `{1, 2, 4, 8}`
does not extend to a perfect difference set modulo `p ^ 2 + p + 1` for any prime `p`. -/
theorem not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct {p : ℕ} (hp : p.Prime)
    {B : Set ℤ} (hsub : ({1, 2, 4, 8} : Set ℤ) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B (p ^ 2 + p + 1) := by
  classical
  intro hB
  let v : ℕ := p ^ 2 + p + 1
  have hv_pos : 0 < v := by positivity
  let _ : NeZero v := ⟨hv_pos.ne'⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have h18 : ((1 : ℤ) : ZMod (2 ^ 2 + 2 + 1)) = ((8 : ℤ) : ZMod (2 ^ 2 + 2 + 1)) := by decide
    have h1B : (1 : ℤ) ∈ B := hsub (by simp)
    have h8B : (8 : ℤ) ∈ B := hsub (by simp)
    exact absurd (hB.injOn_intCast h1B h8B h18) (by decide)
  have hp3 : 3 ≤ p := by omega
  have hv13 : 13 ≤ v := by dsimp [v]; nlinarith
  obtain ⟨-, hC⟩ := isPerfectDifferenceSetMod_iff_injOn_and_image.mp hB
  let C : Set (ZMod v) := (Int.cast : ℤ → ZMod v) '' B
  let F : Finset (ZMod v) := C.toFinset
  have hF_coe : (F : Set (ZMod v)) = C := Set.coe_toFinset C
  have hoff_inj : (F.offDiag : Set (ZMod v × ZMod v)).InjOn (fun q ↦ q.1 - q.2) := by
    rw [Finset.coe_offDiag, hF_coe]; exact hC.injOn
  have himg_eq :
      F.offDiag.image (fun q ↦ q.1 - q.2) = (Finset.univ : Finset (ZMod v)).erase 0 := by
    ext d
    simp only [F, Finset.mem_image, Finset.mem_offDiag, Set.mem_toFinset, Finset.mem_erase,
      Finset.mem_univ, and_true]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩
      exact hC.mapsTo ⟨hx, hy, hne⟩
    · obtain ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩ := hC.surjOn hd
      exact ⟨(x, y), ⟨hx, hy, hne⟩, rfl⟩
  have hsq : #F * #F = (p + 1) * p + #F := by
    have h1 := congrArg Finset.card himg_eq
    rw [Finset.card_image_of_injOn hoff_inj, Finset.offDiag_card,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card v] at h1
    have hle : #F ≤ #F * #F := Nat.le_mul_self #F
    have hp_mul : (p + 1) * p = p ^ 2 + p := by ring
    dsimp [v] at h1
    omega
  have hC_card : Nat.card C = p + 1 := by
    rw [Nat.card_coe_set_eq, ← hF_coe, Set.ncard_coe_finset]
    rcases lt_trichotomy #F (p + 1) with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  have heven_C : Even (Nat.card C) := by
    rw [hC_card]
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp_ne2
    exact ⟨k + 1, by omega⟩
  have h2u : IsUnit (2 : ZMod v) := isUnit_two_zmod_sq_add_add_one p
  have h1C : (1 : ZMod v) ∈ C := ⟨1, hsub (by simp), by simp⟩
  have h2C : (2 : ZMod v) ∈ C := ⟨2, hsub (by simp), by simp⟩
  have h4C : (4 : ZMod v) ∈ C := ⟨4, hsub (by simp), by simp⟩
  have h8C : (8 : ZMod v) ∈ C := ⟨8, hsub (by simp), by simp⟩
  obtain ⟨b, d, hd_bij, hbd, -⟩ :=
    hC.exists_bijective_two_mul_sub_one_partner heven_C h2u h2C
  have hforce_one : ∀ {x : C} {k : ℕ} {z : ZMod v},
      0 < k → k < v → z ∈ C → z - 1 = (k : ZMod v) →
      (d x : ZMod v) = 2 * ((k : ZMod v) + 1) → x = ⟨1, h1C⟩ := by
    intro x k z hk_pos hk_lt hzC hzk hdx
    have hk0 : (k : ZMod v) ≠ 0 := by
      simpa only [Nat.cast_zero] using natCast_zmod_ne_of_lt hk_lt hv_pos hk_pos.ne'
    have hmul2 :
        2 * (b x : ZMod v) = 2 * ((x : ZMod v) + (k : ZMod v)) := by rw [hbd x, hdx]; ring
    have hbx : (b x : ZMod v) = (x : ZMod v) + (k : ZMod v) := h2u.mul_right_inj.mp hmul2
    have hbx_sub : (b x : ZMod v) - (x : ZMod v) = z - 1 := by rw [hbx, add_sub_cancel_left, hzk]
    have hbx_ne : (b x : ZMod v) ≠ (x : ZMod v) :=
      sub_ne_zero.mp (by rw [hbx, add_sub_cancel_left]; exact hk0)
    have hz1_ne : z ≠ 1 := sub_ne_zero.mp (hzk.trans_ne hk0)
    have hp₁ : ((b x : ZMod v), (x : ZMod v)) ∈ C.offDiag := ⟨(b x).2, x.2, hbx_ne⟩
    have hp₂ : (z, (1 : ZMod v)) ∈ C.offDiag := ⟨hzC, h1C, hz1_ne⟩
    have hpair := (isAddPerfectDifferenceSet_iff.mp hC).injOn hp₁ hp₂ hbx_sub
    exact Subtype.ext (congrArg Prod.snd hpair)
  obtain ⟨x₄, hx₄⟩ := hd_bij.2 ⟨4, h4C⟩
  have hx₄_eq : x₄ = ⟨1, h1C⟩ :=
    hforce_one (k := 1) (z := 2) (by omega) (by omega) h2C (by norm_num) (by rw [hx₄]; norm_num)
  obtain ⟨x₈, hx₈⟩ := hd_bij.2 ⟨8, h8C⟩
  have hx₈_eq : x₈ = ⟨1, h1C⟩ :=
    hforce_one (k := 3) (z := 4) (by omega) (by omega) h4C (by norm_num) (by rw [hx₈]; norm_num)
  have h48 : (4 : ZMod v) = (8 : ZMod v) := by
    have hd4 : d ⟨1, h1C⟩ = ⟨4, h4C⟩ := hx₄_eq ▸ hx₄
    have hd8 : d ⟨1, h1C⟩ = ⟨8, h8C⟩ := hx₈_eq ▸ hx₈
    exact congrArg Subtype.val (hd4.symm.trans hd8)
  exact natCast_zmod_ne_of_lt (a := 4) (b := 8) (by omega) (by omega) (by decide) h48

/-- Natural-number embedding form of
`not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct`: the image of
`{1, 2, 4, 8} : Set ℕ` under `Nat.cast` does not extend to a perfect difference set modulo
`p ^ 2 + p + 1` for any prime `p`. -/
theorem not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct_nat {p : ℕ} (hp : p.Prime)
    {B : Set ℤ} (hsub : ((Nat.cast : ℕ → ℤ) '' ({1, 2, 4, 8} : Set ℕ)) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B (p ^ 2 + p + 1) := by
  refine not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct hp (Set.Subset.trans ?_ hsub)
  rintro x (rfl | rfl | rfl | rfl)
  exacts [⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩, ⟨4, by simp, rfl⟩, ⟨8, by simp, rfl⟩]

/-! ### Prime-Hypothesis Sharpness Witness Modulo `73 = 8 ^ 2 + 8 + 1` -/

private def twoPowMod73NonOneFinset : Finset (ZMod 73) := {2, 4, 8, 16, 32, 64, 55, 37}
private def twoPowMod73Finset : Finset (ZMod 73) := insert 1 twoPowMod73NonOneFinset

private lemma card_twoPowMod73NonOneFinset : #twoPowMod73NonOneFinset = 8 := by decide
private lemma card_twoPowMod73Finset : #twoPowMod73Finset = 9 := by decide
private lemma pow_nine_eq_one_of_mem_twoPowMod73Finset :
    ∀ y ∈ twoPowMod73Finset, y ^ 9 = 1 := by decide
private lemma pow_eight_mem_twoPowMod73Finset :
    ∀ y ∈ twoPowMod73Finset, y ^ 8 ∈ twoPowMod73Finset := by decide
private lemma mul_mem_twoPowMod73Finset {x z : ZMod 73}
    (hx : x ∈ twoPowMod73Finset) (hz : z ∈ twoPowMod73Finset) :
    x * z ∈ twoPowMod73Finset := by
  have h2 : ∀ y ∈ twoPowMod73Finset, 2 * y ∈ twoPowMod73Finset := by decide
  have hpow : ∀ y ∈ twoPowMod73Finset, ∃ k < 9, y = (2 : ZMod 73) ^ k := by decide
  obtain ⟨k, -, rfl⟩ := hpow x hx; clear hx
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [pow_succ', mul_assoc]; exact h2 _ ih

private lemma isAddPerfectDifferenceSet_coe_twoPowMod73Finset :
    IsAddPerfectDifferenceSet (twoPowMod73Finset : Set (ZMod 73)) := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  have hcoset_inj : (twoPowMod73NonOneFinset : Set (ZMod 73)).InjOn (fun u ↦ (u - 1) ^ 9) :=
    Finset.injOn_of_card_image_eq (by
      rw [(by decide : #(twoPowMod73NonOneFinset.image fun u ↦ (u - 1) ^ 9) = 8),
        card_twoPowMod73NonOneFinset])
  have hinj_set :
      (twoPowMod73Finset : Set (ZMod 73)).offDiag.InjOn (fun p ↦ p.1 - p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁, hne₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂, hne₂⟩ hsub
    dsimp only at hsub
    have hx₁F : x₁ ∈ twoPowMod73Finset := Finset.mem_coe.mp hx₁
    have hy₁F : y₁ ∈ twoPowMod73Finset := Finset.mem_coe.mp hy₁
    have hx₂F : x₂ ∈ twoPowMod73Finset := Finset.mem_coe.mp hx₂
    have hy₂F : y₂ ∈ twoPowMod73Finset := Finset.mem_coe.mp hy₂
    have hy₁_9 : y₁ ^ 9 = 1 := pow_nine_eq_one_of_mem_twoPowMod73Finset y₁ hy₁F
    have hy₂_9 : y₂ ^ 9 = 1 := pow_nine_eq_one_of_mem_twoPowMod73Finset y₂ hy₂F
    let u₁ : ZMod 73 := x₁ * y₁ ^ 8
    let u₂ : ZMod 73 := x₂ * y₂ ^ 8
    have hu₁y₁ : u₁ * y₁ = x₁ := by dsimp [u₁]; rw [mul_assoc, ← pow_succ, hy₁_9, mul_one]
    have hu₂y₂ : u₂ * y₂ = x₂ := by dsimp [u₂]; rw [mul_assoc, ← pow_succ, hy₂_9, mul_one]
    have hu₁_ne : u₁ ≠ 1 := fun h ↦ hne₁ (by rw [← hu₁y₁, h, one_mul])
    have hu₂_ne : u₂ ≠ 1 := fun h ↦ hne₂ (by rw [← hu₂y₂, h, one_mul])
    have hu₁_mem : u₁ ∈ twoPowMod73NonOneFinset := Finset.mem_of_mem_insert_of_ne
      (mul_mem_twoPowMod73Finset hx₁F (pow_eight_mem_twoPowMod73Finset y₁ hy₁F)) hu₁_ne
    have hu₂_mem : u₂ ∈ twoPowMod73NonOneFinset := Finset.mem_of_mem_insert_of_ne
      (mul_mem_twoPowMod73Finset hx₂F (pow_eight_mem_twoPowMod73Finset y₂ hy₂F)) hu₂_ne
    have hprod_eq : (u₁ - 1) * y₁ = (u₂ - 1) * y₂ := by linear_combination hsub + hu₁y₁ - hu₂y₂
    have hpow_eq : (u₁ - 1) ^ 9 = (u₂ - 1) ^ 9 := by
      calc (u₁ - 1) ^ 9 = ((u₁ - 1) * y₁) ^ 9 := by rw [mul_pow, hy₁_9, mul_one]
        _ = ((u₂ - 1) * y₂) ^ 9 := by rw [hprod_eq]
        _ = (u₂ - 1) ^ 9 := by rw [mul_pow, hy₂_9, mul_one]
    have hu_eq : u₁ = u₂ := hcoset_inj hu₁_mem hu₂_mem hpow_eq
    rw [hu_eq] at hprod_eq hu₁y₁
    have hy_eq : y₁ = y₂ := mul_left_cancel₀ (sub_ne_zero.mpr hu₂_ne) hprod_eq
    exact Prod.ext (by rw [← hu₁y₁, hy_eq, hu₂y₂]) hy_eq
  have himg_eq :
      (twoPowMod73Finset.offDiag.image fun p ↦ p.1 - p.2) =
        (Finset.univ : Finset (ZMod 73)).erase 0 :=
    Finset.eq_of_subset_of_card_le
      (fun d hd ↦ by
        rcases Finset.mem_image.mp hd with ⟨⟨x, y⟩, hxy, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hxy).2.2, Finset.mem_univ _⟩)
      (by
        rw [Finset.card_image_of_injOn (Finset.coe_offDiag twoPowMod73Finset ▸ hinj_set),
          Finset.offDiag_card, card_twoPowMod73Finset,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card 73])
  have hcoe_img :
      (fun p : ZMod 73 × ZMod 73 ↦ p.1 - p.2) ''
        (twoPowMod73Finset : Set (ZMod 73)).offDiag = {d : ZMod 73 | d ≠ 0} := by
    rw [← Finset.coe_offDiag, ← Finset.coe_image, himg_eq]; ext d; simp
  rw [isAddPerfectDifferenceSet_iff]
  exact ⟨fun p hp ↦ hcoe_img ▸ Set.mem_image_of_mem _ hp, hinj_set, hcoe_img ▸ Set.Subset.rfl⟩

private lemma isPerfectDifferenceSetMod_of_finset_image_eq_twoPowMod73
    {S : Finset ℤ} (hcard : #S = 9)
    (himg : S.image (Int.cast : ℤ → ZMod 73) = twoPowMod73Finset) :
    IsPerfectDifferenceSetMod (S : Set ℤ) 73 := by
  rw [isPerfectDifferenceSetMod_iff_injOn_and_image]
  exact ⟨Finset.injOn_of_card_image_eq (by rw [himg, card_twoPowMod73Finset, hcard]),
    by rw [← Finset.coe_image, himg]; exact isAddPerfectDifferenceSet_coe_twoPowMod73Finset⟩

private lemma coe_finset_int_nine (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℤ) :
    (({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉} : Finset ℤ) : Set ℤ) =
      {a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉} := by simp

/-- Modular congruence `{1, 2, 4, 8, 16, 32, 64, 128, 256} ≡ {1, 2, 4, 8, 16, 32, 64, 55, 37}`
in `ZMod 73`. -/
theorem image_intCast_twoPow_seventyThree_eq :
    ((Int.cast : ℤ → ZMod 73) '' ({1, 2, 4, 8, 16, 32, 64, 128, 256} : Set ℤ)) =
      ((Int.cast : ℤ → ZMod 73) '' ({1, 2, 4, 8, 16, 32, 64, 55, 37} : Set ℤ)) := by
  rw [← coe_finset_int_nine, ← coe_finset_int_nine, ← Finset.coe_image, ← Finset.coe_image,
    (by decide : ({1, 2, 4, 8, 16, 32, 64, 128, 256} : Finset ℤ).image
      (Int.cast : ℤ → ZMod 73) = twoPowMod73Finset),
    (by decide : ({1, 2, 4, 8, 16, 32, 64, 55, 37} : Finset ℤ).image
      (Int.cast : ℤ → ZMod 73) = twoPowMod73Finset)]

/-- The reduced powers-of-two residue set `{1, 2, 4, 8, 16, 32, 64, 55, 37}` contains
`{1, 2, 4, 8}` and represents a perfect difference set modulo `8 ^ 2 + 8 + 1 = 73`. -/
theorem isPerfectDifferenceSetMod_reducedTwoPow_seventyThree :
    ({1, 2, 4, 8} : Set ℤ) ⊆ ({1, 2, 4, 8, 16, 32, 64, 55, 37} : Set ℤ) ∧
      IsPerfectDifferenceSetMod ({1, 2, 4, 8, 16, 32, 64, 55, 37} : Set ℤ) (8 ^ 2 + 8 + 1) := by
  refine ⟨by rintro x (rfl | rfl | rfl | rfl) <;> simp, ?_⟩
  rw [show 8 ^ 2 + 8 + 1 = 73 by norm_num, ← coe_finset_int_nine]
  exact isPerfectDifferenceSetMod_of_finset_image_eq_twoPowMod73 (by decide) (by decide)

/-- The nine initial powers of two `{1, 2, 4, 8, 16, 32, 64, 128, 256}` contain `{1, 2, 4, 8}`
and represent a perfect difference set modulo `73`. -/
theorem isPerfectDifferenceSetMod_twoPow_seventyThree :
    ({1, 2, 4, 8} : Set ℤ) ⊆ ({1, 2, 4, 8, 16, 32, 64, 128, 256} : Set ℤ) ∧
      IsPerfectDifferenceSetMod ({1, 2, 4, 8, 16, 32, 64, 128, 256} : Set ℤ) 73 := by
  refine ⟨by rintro x (rfl | rfl | rfl | rfl) <;> simp, ?_⟩
  rw [← coe_finset_int_nine]
  exact isPerfectDifferenceSetMod_of_finset_image_eq_twoPowMod73 (by decide) (by decide)

/-- Sharpness of the primality assumption in
`not_isPerfectDifferenceSetMod_one_two_four_eight_prime_direct`: there exists a composite
parameter `q = 8` (`¬ q.Prime`) for which `{1, 2, 4, 8}` extends to a perfect difference set modulo
`q ^ 2 + q + 1`. -/
theorem exists_not_prime_isPerfectDifferenceSetMod_one_two_four_eight_direct :
    ∃ (q : ℕ) (B : Set ℤ), ¬ q.Prime ∧ ({1, 2, 4, 8} : Set ℤ) ⊆ B ∧
      IsPerfectDifferenceSetMod B (q ^ 2 + q + 1) :=
  ⟨8, {1, 2, 4, 8, 16, 32, 64, 55, 37}, by decide,
    isPerfectDifferenceSetMod_reducedTwoPow_seventyThree.1,
    isPerfectDifferenceSetMod_reducedTwoPow_seventyThree.2⟩

end

end Papers.arxiv_2510_19804

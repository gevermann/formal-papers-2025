module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Yizhi Huang, Shivam
   Nadimpalli, Rocco A. Servedio, Tianqi Yang, "Halfspaces are hard to test with relative
   error", arXiv:2511.06171, https://arxiv.org/abs/2511.06171. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for Relative-Error Halfspace Testing Lower Bound

Foundational definitions for the formalization of `arXiv:2511.06171` (*Halfspaces are hard to
test with relative error* by Xi Chen, Anindya De, Yizhi Huang, Shivam Nadimpalli, Rocco A.
Servedio, and Tianqi Yang).

## Main definitions

* `Papers.arxiv_2511_06171.BitString`, `xorBitString`, `hammingSphere`, `hammingBall`:
  Boolean hypercube points, coordinatewise XOR, and Hamming spheres/balls.
* `Papers.arxiv_2511_06171.relDist`, `relDistToClass`: relative-error distance of Boolean
  functions (`sections/preliminaries-Boolean.tex:35-39`).
* `Papers.arxiv_2511_06171.DetNonAdaptiveTester`, `DetAdaptiveTester`,
  `IsRelativeErrorTester`: deterministic and randomized relative-error testing algorithms with
  `SAMP` and `MQ` access (`sections/preliminaries-Boolean.tex:30-39`,
  `sections/Boolean-lower-bound.tex:742-759`).
* `Papers.arxiv_2511_06171.deltaParam`, `radiusParam`, `sampleParam`, `hyperplaneParam`,
  `queryParam`: concrete lower-bound parameters (`sections/Boolean-lower-bound.tex:48-66,109,742`).
* `Papers.arxiv_2511_06171.yesFunction`, `yesDist`, `noFunction`, `noDist`: the hard
  yes- and no-distributions over Boolean functions (`sections/Boolean-lower-bound.tex:74-135`).

## Main results

* `Papers.arxiv_2511_06171.isLTF_yesFunction`: every function in the support of `yesDist` is
  a halfspace (linear threshold function).
* `Papers.arxiv_2511_06171.DetAdaptiveTester.eval_toNonAdaptive`: simulating a `q`-query
  adaptive tester with `2 ^ q - 1` non-adaptive queries (`sections/intro.tex:146`).
* `Papers.arxiv_2511_06171.relDistToClass_isLTF_comp_xor`: XOR-invariance of relative distance
  to the class of halfspaces.
-/

public section

namespace Papers.arxiv_2511_06171

open Finset Filter
open scoped BigOperators Topology

/-! ### Boolean Hypercube, XOR, and Hamming Spheres -/

/-- A point in the `n`-dimensional Boolean hypercube `{0, 1}^n`. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- The all-zero string `0^n` in `{0, 1}^n`. -/
abbrev zeroBitString (n : ℕ) : BitString n := Function.const (Fin n) false

/-- Coordinatewise XOR on `{0, 1}^n`. -/
def xorBitString {n : ℕ} (x y : BitString n) : BitString n :=
  fun i => xor (x i) (y i)

@[simp]
theorem xorBitString_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    xorBitString x y i = xor (x i) (y i) := by rfl

@[simp]
theorem zeroBitString_apply {n : ℕ} (i : Fin n) : zeroBitString n i = false := rfl

@[simp]
theorem xorBitString_self {n : ℕ} (x : BitString n) :
    xorBitString x x = zeroBitString n := by
  funext i; simp [xorBitString, zeroBitString]

theorem xorBitString_comm {n : ℕ} (x y : BitString n) :
    xorBitString x y = xorBitString y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

theorem xorBitString_assoc {n : ℕ} (x y z : BitString n) :
    xorBitString (xorBitString x y) z = xorBitString x (xorBitString y z) := by
  funext i; exact Bool.xor_assoc (x i) (y i) (z i)

@[simp]
theorem xorBitString_zero_left {n : ℕ} (x : BitString n) :
    xorBitString (zeroBitString n) x = x := by
  funext i; simp [xorBitString, zeroBitString]

@[simp]
theorem xorBitString_zero_right {n : ℕ} (x : BitString n) :
    xorBitString x (zeroBitString n) = x := by
  funext i; simp [xorBitString, zeroBitString]

@[simp]
theorem xorBitString_cancel_right {n : ℕ} (x z : BitString n) :
    xorBitString (xorBitString x z) z = x := by
  rw [xorBitString_assoc, xorBitString_self, xorBitString_zero_right]

@[simp]
theorem xorBitString_cancel_left {n : ℕ} (x z : BitString n) :
    xorBitString z (xorBitString z x) = x := by
  rw [← xorBitString_assoc, xorBitString_self, xorBitString_zero_left]

/-- Coordinatewise XOR by a fixed string `z` is a self-inverse bijection on `BitString n`. -/
def xorEquiv {n : ℕ} (z : BitString n) : BitString n ≃ BitString n where
  toFun x := xorBitString x z
  invFun x := xorBitString x z
  left_inv x := xorBitString_cancel_right x z
  right_inv x := xorBitString_cancel_right x z

@[simp]
theorem xorEquiv_apply {n : ℕ} (z x : BitString n) :
    xorEquiv z x = xorBitString x z := by rfl

@[simp]
theorem xorEquiv_symm {n : ℕ} (z : BitString n) :
    (xorEquiv z).symm = xorEquiv z := by rfl

/-- Coordinatewise XOR by `z` preserves Hamming distance. -/
theorem hammingDist_xorBitString_right {n : ℕ} (x y z : BitString n) :
    hammingDist (xorBitString x z) (xorBitString y z) = hammingDist x y := by
  simp only [hammingDist, xorBitString]
  congr 1; ext i; cases x i <;> cases y i <;> cases z i <;> simp

/-- Hamming distance to `z` equals Hamming distance of `x ⊕ z` to `0^n`. -/
theorem hammingDist_eq_hammingDist_xor_zero {n : ℕ} (x z : BitString n) :
    hammingDist x z = hammingDist (xorBitString x z) (zeroBitString n) := by
  rw [← hammingDist_xorBitString_right x z z, xorBitString_self]

/-- Hamming distance to `0^n` equals the number of `true` coordinates. -/
theorem hammingDist_zeroBitString {n : ℕ} (x : BitString n) :
    hammingDist x (zeroBitString n) = #{i : Fin n | x i = true} := by
  simp [hammingDist, zeroBitString]

/-- The support `{i : Fin n | x i = true}` of a bit string `x`. -/
def bitSupport {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  univ.filter fun i => x i = true

@[simp]
theorem mem_bitSupport {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ bitSupport x ↔ x i = true := by
  simp [bitSupport]

theorem card_bitSupport {n : ℕ} (x : BitString n) :
    (bitSupport x).card = hammingDist x (zeroBitString n) :=
  (hammingDist_zeroBitString x).symm

/-- The Hamming sphere `Sphere_r(z) = {x ∈ {0, 1}^n : ham(x, z) = r}`. -/
def hammingSphere {n : ℕ} (z : BitString n) (r : ℕ) : Finset (BitString n) :=
  univ.filter fun x => hammingDist x z = r

/-- The Hamming ball `B_r(z) = {x ∈ {0, 1}^n : ham(x, z) ≤ r}`. -/
def hammingBall {n : ℕ} (z : BitString n) (r : ℕ) : Finset (BitString n) :=
  univ.filter fun x => hammingDist x z ≤ r

theorem mem_hammingSphere {n : ℕ} {z x : BitString n} {r : ℕ} :
    x ∈ hammingSphere z r ↔ hammingDist x z = r := by
  simp [hammingSphere]

theorem mem_hammingBall {n : ℕ} {z x : BitString n} {r : ℕ} :
    x ∈ hammingBall z r ↔ hammingDist x z ≤ r := by
  simp [hammingBall]

theorem hammingSphere_subset_hammingBall {n : ℕ} (z : BitString n) (r : ℕ) :
    hammingSphere z r ⊆ hammingBall z r := fun _ hx =>
  mem_hammingBall.2 (mem_hammingSphere.1 hx).le

/-- `hammingSphere z r` is the image of `hammingSphere (zeroBitString n) r` under `xorEquiv z`. -/
theorem hammingSphere_eq_map_xor {n : ℕ} (z : BitString n) (r : ℕ) :
    hammingSphere z r = (hammingSphere (zeroBitString n) r).map (xorEquiv z).toEmbedding := by
  ext x
  simp only [mem_hammingSphere, Finset.mem_map, Equiv.coe_toEmbedding, xorEquiv_apply]
  constructor
  · intro hx
    refine ⟨xorBitString x z, ?_, xorBitString_cancel_right x z⟩
    rwa [← hammingDist_eq_hammingDist_xor_zero]
  · rintro ⟨y, hy, rfl⟩
    rw [hammingDist_eq_hammingDist_xor_zero, xorBitString_cancel_right]
    exact hy

/-- `hammingBall z r` is the image of `hammingBall (zeroBitString n) r` under `xorEquiv z`. -/
theorem hammingBall_eq_map_xor {n : ℕ} (z : BitString n) (r : ℕ) :
    hammingBall z r = (hammingBall (zeroBitString n) r).map (xorEquiv z).toEmbedding := by
  ext x
  simp only [mem_hammingBall, Finset.mem_map, Equiv.coe_toEmbedding, xorEquiv_apply]
  constructor
  · intro hx
    refine ⟨xorBitString x z, ?_, xorBitString_cancel_right x z⟩
    rwa [← hammingDist_eq_hammingDist_xor_zero]
  · rintro ⟨y, hy, rfl⟩
    rw [hammingDist_eq_hammingDist_xor_zero, xorBitString_cancel_right]
    exact hy

/-- The Hamming sphere `Sphere_r(z)` has cardinality `n.choose r`. -/
theorem card_hammingSphere {n : ℕ} (z : BitString n) (r : ℕ) :
    (hammingSphere z r).card = n.choose r := by
  rw [hammingSphere_eq_map_xor, card_map]
  have hcard : (hammingSphere (zeroBitString n) r).card =
      ((univ : Finset (Fin n)).powersetCard r).card := by
    refine Finset.card_bij (fun x _ => bitSupport x) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => ?_) (fun S hS => ?_)
    · rw [mem_powersetCard, card_bitSupport]
      exact ⟨subset_univ _, mem_hammingSphere.1 hx⟩
    · funext i
      have hi : i ∈ bitSupport x₁ ↔ i ∈ bitSupport x₂ := by rw [h]
      simp only [mem_bitSupport] at hi
      exact Bool.eq_iff_iff.2 hi
    · rw [mem_powersetCard] at hS
      refine ⟨fun i => decide (i ∈ S), mem_hammingSphere.2 ?_, ?_⟩
      · rw [← card_bitSupport]
        convert hS.2
        ext i; simp
      · ext i; simp
  rw [hcard, card_powersetCard, card_univ, Fintype.card_fin]

theorem hammingSphere_nonempty {n : ℕ} (z : BitString n) {r : ℕ} (hr : r ≤ n) :
    (hammingSphere z r).Nonempty :=
  Finset.card_pos.1 (by rw [card_hammingSphere]; exact Nat.choose_pos hr)

theorem hammingBall_nonempty {n : ℕ} (z : BitString n) (r : ℕ) :
    (hammingBall z r).Nonempty :=
  ⟨z, mem_hammingBall.2 (by simp)⟩

/-- The Hamming ball `B_r(z)` has cardinality `∑ k ∈ range (r + 1), n.choose k`. -/
theorem card_hammingBall {n : ℕ} (z : BitString n) (r : ℕ) :
    (hammingBall z r).card = ∑ k ∈ range (r + 1), n.choose k := by
  have hpart : hammingBall z r = (range (r + 1)).biUnion (hammingSphere z) := by
    ext x
    simp only [mem_hammingBall, mem_biUnion, mem_range, mem_hammingSphere, Nat.lt_succ_iff]
    exact ⟨fun hx => ⟨hammingDist x z, hx, rfl⟩, fun ⟨k, hk, hkx⟩ => hkx ▸ hk⟩
  rw [hpart, card_biUnion]
  · exact sum_congr rfl fun k _ => card_hammingSphere z k
  · intro i _ j _ hij
    exact Finset.disjoint_left.2 fun x hxi hxj =>
      hij ((mem_hammingSphere.1 hxi).symm.trans (mem_hammingSphere.1 hxj))

/-! ### Relative Distance and Linear Threshold Functions -/

/-- The set of satisfying assignments `f⁻¹(1)` of a Boolean function `f`. -/
def satisfyingSet {n : ℕ} (f : BitString n → Bool) : Finset (BitString n) :=
  univ.filter fun x => f x = true

theorem mem_satisfyingSet {n : ℕ} {f : BitString n → Bool} {x : BitString n} :
    x ∈ satisfyingSet f ↔ f x = true := by
  simp [satisfyingSet]

/-- The relative distance `reldist(f, g) = |f⁻¹(1) △ g⁻¹(1)| / |f⁻¹(1)|` between Boolean
functions (`sections/preliminaries-Boolean.tex:38`). When `f⁻¹(1) = ∅`, this evaluates to `0`. -/
noncomputable def relDist {n : ℕ} (f g : BitString n → Bool) : ℝ :=
  (hammingDist f g : ℝ) / ((satisfyingSet f).card : ℝ)

theorem relDist_nonneg {n : ℕ} (f g : BitString n → Bool) : 0 ≤ relDist f g := by
  unfold relDist; positivity

theorem relDist_eq_div {n : ℕ} (f g : BitString n → Bool) :
    relDist f g = (hammingDist f g : ℝ) / ((satisfyingSet f).card : ℝ) := by rfl

@[simp]
theorem relDist_self {n : ℕ} (f : BitString n → Bool) : relDist f f = 0 := by
  simp [relDist]

/-- Relative distance from `f` to a class `C` of Boolean functions:
`reldist(f, C) = min_{g ∈ C} reldist(f, g)` (`sections/preliminaries-Boolean.tex:35`). -/
noncomputable def relDistToClass {n : ℕ} (f : BitString n → Bool)
    (C : (BitString n → Bool) → Prop) : ℝ :=
  sInf (relDist f '' {g | C g})

theorem relDistToClass_le {n : ℕ} {f g : BitString n → Bool}
    {C : (BitString n → Bool) → Prop} (hg : C g) :
    relDistToClass f C ≤ relDist f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨h, -, rfl⟩
  exact relDist_nonneg f h

theorem exists_relDist_eq_relDistToClass {n : ℕ} (f : BitString n → Bool)
    {C : (BitString n → Bool) → Prop} (hC : ∃ g, C g) :
    ∃ g, C g ∧ relDist f g = relDistToClass f C := by
  classical
  let S : Finset (BitString n → Bool) := univ.filter C
  have hS : S.Nonempty := let ⟨g, hg⟩ := hC; ⟨g, mem_filter.2 ⟨mem_univ g, hg⟩⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image S (relDist f) hS
  have hCg : C g := (mem_filter.1 hg).2
  refine ⟨g, hCg, le_antisymm ?_ (relDistToClass_le hCg)⟩
  exact le_csInf (let ⟨h, hh⟩ := hC; ⟨relDist f h, h, hh, rfl⟩)
    (by rintro _ ⟨h, hh, rfl⟩; exact hmin h (mem_filter.2 ⟨mem_univ h, hh⟩))

theorem le_relDistToClass_iff {n : ℕ} {f : BitString n → Bool}
    {C : (BitString n → Bool) → Prop} (hC : ∃ g, C g) {ε : ℝ} :
    ε ≤ relDistToClass f C ↔ ∀ g, C g → ε ≤ relDist f g := by
  refine ⟨fun h g hg => h.trans (relDistToClass_le hg), fun h => ?_⟩
  obtain ⟨g, hg, hmin⟩ := exists_relDist_eq_relDistToClass f hC
  exact hmin ▸ h g hg

theorem relDistToClass_eq_zero_of_mem {n : ℕ} {f : BitString n → Bool}
    {C : (BitString n → Bool) → Prop} (hf : C f) :
    relDistToClass f C = 0 := by
  refine le_antisymm ?_ ?_
  · exact (relDistToClass_le hf).trans_eq (relDist_self f)
  · exact (le_relDistToClass_iff ⟨f, hf⟩).2 fun g _ => relDist_nonneg f g

/-- Composing with coordinatewise XOR preserves relative distance. -/
theorem relDist_comp_xor {n : ℕ} (f g : BitString n → Bool) (z : BitString n) :
    relDist (fun x => f (xorBitString x z)) (fun x => g (xorBitString x z)) = relDist f g := by
  unfold relDist
  have hham : hammingDist (fun x => f (xorBitString x z)) (fun x => g (xorBitString x z)) =
      hammingDist f g := by
    simp only [hammingDist]
    exact Finset.card_bij (fun x _ => xorBitString x z)
      (fun x hx => by simpa using hx)
      (fun x₁ _ x₂ _ h => (xorEquiv z).injective h)
      (fun y hy => ⟨xorBitString y z, by simpa using hy, xorBitString_cancel_right y z⟩)
  have hsat : (satisfyingSet (fun x => f (xorBitString x z))).card = (satisfyingSet f).card :=
    Finset.card_bij (fun x _ => xorBitString x z)
      (fun x hx => by simpa [mem_satisfyingSet] using hx)
      (fun x₁ _ x₂ _ h => (xorEquiv z).injective h)
      (fun y hy => ⟨xorBitString y z, by simpa [mem_satisfyingSet] using hy,
        xorBitString_cancel_right y z⟩)
  rw [hham, hsat]

/-- Halfspaces (linear threshold functions) on `{0, 1}^n`, reusing
`Cslib.Circuits.Boolean.WeightedThreshold.IsLTF`. -/
abbrev IsHalfspace {n : ℕ} (f : BitString n → Bool) : Prop :=
  Cslib.Circuits.Boolean.WeightedThreshold.IsLTF f

/-- Composing a halfspace with coordinatewise XOR yields a halfspace. -/
theorem isHalfspace_comp_xor {n : ℕ} {f : BitString n → Bool} (hf : IsHalfspace f)
    (z : BitString n) : IsHalfspace (fun x => f (xorBitString x z)) := by
  rcases hf with ⟨a, θ, ha⟩
  let a' : Fin n → ℝ := fun i => if z i then -a i else a i
  let θ' : ℝ := θ - ∑ i : Fin n, if z i then a i else 0
  refine ⟨a', θ', fun u => ?_⟩
  dsimp only
  rw [ha (xorBitString u z)]
  simp only [Cslib.Circuits.Boolean.WeightedThreshold.ltfEval, a', θ', xorBitString]
  congr 1
  have hsum : ∑ i : Fin n, (if z i then -a i else a i) * ((u i).toNat : ℝ) =
      (∑ i : Fin n, a i * ((xor (u i) (z i)).toNat : ℝ)) -
        ∑ i : Fin n, if z i then a i else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases z i <;> cases u i <;> simp
  rw [hsum, sub_le_sub_iff_right]

/-- Relative distance to `IsHalfspace` is invariant under coordinatewise XOR. -/
theorem relDistToClass_isHalfspace_comp_xor {n : ℕ} (f : BitString n → Bool) (z : BitString n) :
    relDistToClass (fun x => f (xorBitString x z)) IsHalfspace = relDistToClass f IsHalfspace := by
  have hne : ∃ g : BitString n → Bool, IsHalfspace g :=
    ⟨fun _ => false, Cslib.Circuits.Boolean.WeightedThreshold.isLTF_const false⟩
  refine le_antisymm ?_ ?_
  · rw [le_relDistToClass_iff hne]
    intro g hg
    have hcomp : relDist (fun x => f (xorBitString x z)) (fun x => g (xorBitString x z)) =
        relDist f g := relDist_comp_xor f g z
    rw [← hcomp]
    exact relDistToClass_le (isHalfspace_comp_xor hg z)
  · rw [le_relDistToClass_iff hne]
    intro g hg
    have h1 : relDist f (fun x => g (xorBitString x z)) =
        relDist (fun x => f (xorBitString x z)) g := by
      have h := relDist_comp_xor (fun x => f (xorBitString x z)) g z
      have hf_eq : (fun x => f (xorBitString (xorBitString x z) z)) = f :=
        funext fun x => congrArg f (xorBitString_cancel_right x z)
      rw [hf_eq] at h
      exact h
    rw [← h1]
    exact relDistToClass_le (isHalfspace_comp_xor hg z)

/-! ### Relative-Error Testing Algorithms (Non-Adaptive and Adaptive) -/

/-- A deterministic `s`-sample, `q`-query non-adaptive testing algorithm over `{0, 1}^n`:
it receives `s` samples from `SAMP(f)`, selects `q` queries in parallel based on the samples,
and outputs a Boolean verdict based on the samples and the `q` query answers
(`sections/Boolean-lower-bound.tex:755-759`). -/
@[ext]
structure DetNonAdaptiveTester (n s q : ℕ) where
  /-- The `q` non-adaptive query maps `Φ_i : ({0, 1}^n)^s → {0, 1}^n`. -/
  query : Fin q → (Fin s → BitString n) → BitString n
  /-- The final decision function `Ψ` combining samples and query answers. -/
  decide : (Fin s → BitString n) → (Fin q → Bool) → Bool

instance (n s q : ℕ) : Fintype (DetNonAdaptiveTester n s q) :=
  Fintype.ofEquiv
    ((Fin q → (Fin s → BitString n) → BitString n) × ((Fin s → BitString n) → (Fin q → Bool) →
      Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun A => (A.query, A.decide)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Output of a deterministic non-adaptive tester `A` given oracle access to `f` and samples `u`. -/
def DetNonAdaptiveTester.eval {n s q : ℕ} (A : DetNonAdaptiveTester n s q)
    (f : BitString n → Bool) (u : Fin s → BitString n) : Bool :=
  A.decide u (fun i => f (A.query i u))

theorem DetNonAdaptiveTester.eval_eq {n s q : ℕ} (A : DetNonAdaptiveTester n s q)
    (f : BitString n → Bool) (u : Fin s → BitString n) :
    A.eval f u = A.decide u (fun i => f (A.query i u)) := by rfl

/-- The `s`-sample distribution `SAMP(f)^s`: `s` i.i.d. uniform draws from `f⁻¹(1)`. -/
noncomputable def sampleDist {n : ℕ} (f : BitString n → Bool)
    (hf : (satisfyingSet f).Nonempty) (s : ℕ) : PMF (Fin s → BitString n) :=
  Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFinset (satisfyingSet f) hf) s

theorem sampleDist_eq_iid {n : ℕ} (f : BitString n → Bool)
    (hf : (satisfyingSet f).Nonempty) (s : ℕ) :
    sampleDist f hf s =
      Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.uniformOfFinset (satisfyingSet f) hf) s := by rfl

/-- Acceptance probability of a deterministic non-adaptive tester on `f`. -/
noncomputable def DetNonAdaptiveTester.acceptProb {n s q : ℕ} (A : DetNonAdaptiveTester n s q)
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) : ℝ :=
  ((sampleDist f hf s).map (A.eval f) true).toReal

theorem DetNonAdaptiveTester.acceptProb_eq {n s q : ℕ} (A : DetNonAdaptiveTester n s q)
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) :
    A.acceptProb f hf = ((sampleDist f hf s).map (A.eval f) true).toReal := by rfl

/-- Acceptance probability of a randomized non-adaptive tester `T` on `f`. -/
noncomputable def nonAdaptiveAcceptProb {n s q : ℕ} (T : PMF (DetNonAdaptiveTester n s q))
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) : ℝ :=
  (T.bind (fun A => (sampleDist f hf s).map (A.eval f)) true).toReal

theorem nonAdaptiveAcceptProb_eq_sum {n s q : ℕ} (T : PMF (DetNonAdaptiveTester n s q))
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) :
    nonAdaptiveAcceptProb T f hf = ∑ A, (T A).toReal * A.acceptProb f hf := by
  unfold nonAdaptiveAcceptProb DetNonAdaptiveTester.acceptProb
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine sum_congr rfl fun A _ => ENNReal.toReal_mul

theorem nonAdaptiveAcceptProb_pure {n s q : ℕ} (A : DetNonAdaptiveTester n s q)
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) :
    nonAdaptiveAcceptProb (PMF.pure A) f hf = A.acceptProb f hf := by
  simp [nonAdaptiveAcceptProb, DetNonAdaptiveTester.acceptProb]

theorem nonAdaptiveAcceptProb_map_eq {n s₀ q₀ s q : ℕ}
    (T : PMF (DetNonAdaptiveTester n s₀ q₀))
    (φ : DetNonAdaptiveTester n s₀ q₀ → DetNonAdaptiveTester n s q)
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty)
    (hφ : ∀ A, (φ A).acceptProb f hf = A.acceptProb f hf) :
    nonAdaptiveAcceptProb (T.map φ) f hf = nonAdaptiveAcceptProb T f hf := by
  unfold nonAdaptiveAcceptProb
  rw [PMF.bind_map]
  congr 1
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun A => ?_
  congr 1
  have hp := hφ A
  simp only [DetNonAdaptiveTester.acceptProb] at hp
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 hp

/-- A randomized `s`-sample, `q`-query non-adaptive tester `T` is a relative-error `ε`-tester
for class `C` with success probability `p` if it accepts every nonempty `f ∈ C` with probability
at least `p` and accepts every nonempty `f` with `reldist(f, C) ≥ ε` with probability at most
`1 - p` (`sections/preliminaries-Boolean.tex:30-39`). -/
structure IsRelativeErrorTester {n s q : ℕ} (T : PMF (DetNonAdaptiveTester n s q))
    (C : (BitString n → Bool) → Prop) (ε p : ℝ) : Prop where
  /-- Completeness: accepts every function in `C` with probability at least `p`. -/
  accept : ∀ f (hf : (satisfyingSet f).Nonempty), C f → p ≤ nonAdaptiveAcceptProb T f hf
  /-- Soundness: accepts every `ε`-far function with probability at most `1 - p`. -/
  reject : ∀ f (hf : (satisfyingSet f).Nonempty),
    ε ≤ relDistToClass f C → nonAdaptiveAcceptProb T f hf ≤ 1 - p

/-- A deterministic `s`-sample, `q`-query adaptive tester: after receiving `s` samples, it runs a
Boolean decision tree of depth at most `q` making adaptive queries to `MQ(f)`. -/
@[ext]
structure DetAdaptiveTester (n s q : ℕ) where
  /-- The adaptive query decision tree selected as a function of the `s` samples. -/
  tree : (Fin s → BitString n) → Cslib.DecisionTree (BitString n) Bool
  /-- Depth bound: at most `q` adaptive queries on every input. -/
  depth_le : ∀ u, (tree u).depth ≤ q

/-- Output of a deterministic adaptive tester on `f` and samples `u`. -/
def DetAdaptiveTester.eval {n s q : ℕ} (A : DetAdaptiveTester n s q)
    (f : BitString n → Bool) (u : Fin s → BitString n) : Bool :=
  (A.tree u).eval f

/-- Acceptance probability of a randomized adaptive tester `T` on `f`. -/
noncomputable def adaptiveAcceptProb {n s q : ℕ} (T : PMF (DetAdaptiveTester n s q))
    (f : BitString n → Bool) (hf : (satisfyingSet f).Nonempty) : ℝ :=
  (T.bind (fun A => (sampleDist f hf s).map (A.eval f)) true).toReal

/-- A randomized adaptive relative-error `ε`-tester for class `C` with success probability `p`. -/
structure IsAdaptiveRelativeErrorTester {n s q : ℕ} (T : PMF (DetAdaptiveTester n s q))
    (C : (BitString n → Bool) → Prop) (ε p : ℝ) : Prop where
  /-- Completeness: accepts every function in `C` with probability at least `p`. -/
  accept : ∀ f (hf : (satisfyingSet f).Nonempty), C f → p ≤ adaptiveAcceptProb T f hf
  /-- Soundness: accepts every `ε`-far function with probability at most `1 - p`. -/
  reject : ∀ f (hf : (satisfyingSet f).Nonempty),
    ε ≤ relDistToClass f C → adaptiveAcceptProb T f hf ≤ 1 - p

/-- Enumerate all internal query points of a decision tree of depth `≤ d` into `Fin (2 ^ d - 1)`. -/
private def treeQueries {n : ℕ} :
    Cslib.DecisionTree (BitString n) Bool → (d : ℕ) → Fin (2 ^ d - 1) → BitString n
  | _, 0, i => Fin.elim0 i
  | .leaf _, _ + 1, _ => zeroBitString n
  | .node x t₀ t₁, d + 1, i =>
      if h0 : i.val = 0 then x
      else if h1 : i.val - 1 < 2 ^ d - 1 then
        treeQueries t₀ d ⟨i.val - 1, h1⟩
      else
        treeQueries t₁ d ⟨i.val - 2 ^ d, by
          have := i.isLt
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          omega⟩

/-- Evaluate a decision tree of depth `≤ d` from the answers to `treeQueries`. -/
private def treeEvalFromAnswers {n : ℕ} :
    Cslib.DecisionTree (BitString n) Bool → (d : ℕ) → (Fin (2 ^ d - 1) → Bool) → Bool
  | .leaf b, _, _ => b
  | .node _ _ _, 0, _ => false
  | .node _ t₀ t₁, d + 1, ans =>
      have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      let rootAns : Bool := ans ⟨0, by omega⟩
      cond rootAns
        (treeEvalFromAnswers t₁ d fun j => ans ⟨j.val + 2 ^ d, by omega⟩)
        (treeEvalFromAnswers t₀ d fun j => ans ⟨j.val + 1, by omega⟩)

private theorem treeEvalFromAnswers_correct {n : ℕ}
    (t : Cslib.DecisionTree (BitString n) Bool) (d : ℕ) (hd : t.depth ≤ d)
    (f : BitString n → Bool) :
    treeEvalFromAnswers t d (fun i => f (treeQueries t d i)) = t.eval f := by
  induction t generalizing d with
  | leaf b =>
      cases d <;> rfl
  | node x t₀ t₁ ih₀ ih₁ =>
      cases d with
      | zero => simp [Cslib.DecisionTree.depth_node] at hd
      | succ d =>
          simp only [Cslib.DecisionTree.depth_node] at hd
          have h0 : t₀.depth ≤ d := le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hd)
          have h1 : t₁.depth ≤ d := le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hd)
          simp only [treeEvalFromAnswers, Cslib.DecisionTree.eval_node]
          have hroot : treeQueries (.node x t₀ t₁) (d + 1) ⟨0, by
              have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
              have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
              omega⟩ = x := by
            simp [treeQueries]
          rw [hroot]
          cases f x with
          | false =>
              simp only [Bool.cond_false]
              have hleft : (fun j : Fin (2 ^ d - 1) =>
                  f (treeQueries (.node x t₀ t₁) (d + 1) ⟨j.val + 1, by
                    have := j.isLt
                    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
                    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
                    omega⟩)) = fun j => f (treeQueries t₀ d j) := by
                funext j
                simp [treeQueries]
              rw [hleft, ih₀ d h0]
          | true =>
              simp only [Bool.cond_true]
              have hright : (fun j : Fin (2 ^ d - 1) =>
                  f (treeQueries (.node x t₀ t₁) (d + 1) ⟨j.val + 2 ^ d, by
                    have := j.isLt
                    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
                    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
                    omega⟩)) = fun j => f (treeQueries t₁ d j) := by
                funext j
                have hnlt : ¬ (j.val + 2 ^ d - 1 < 2 ^ d - 1) := by
                  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
                simp [treeQueries, hnlt]
              rw [hright, ih₁ d h1]

/-- Simulate any `q`-query adaptive tester by a `(2 ^ q - 1)`-query non-adaptive tester
(`sections/intro.tex:146`). -/
def DetAdaptiveTester.toNonAdaptive {n s q : ℕ} (A : DetAdaptiveTester n s q) :
    DetNonAdaptiveTester n s (2 ^ q - 1) where
  query i u := treeQueries (A.tree u) q i
  decide u ans := treeEvalFromAnswers (A.tree u) q ans

/-- The non-adaptive simulation agrees with the original adaptive tester on all inputs. -/
theorem DetAdaptiveTester.eval_toNonAdaptive {n s q : ℕ} (A : DetAdaptiveTester n s q)
    (f : BitString n → Bool) (u : Fin s → BitString n) :
    A.toNonAdaptive.eval f u = A.eval f u :=
  treeEvalFromAnswers_correct (A.tree u) q (A.depth_le u) f

/-- Every randomized adaptive `(s, q)`-tester yields a randomized non-adaptive
`(s, 2 ^ q - 1)`-tester with identical acceptance probabilities. -/
theorem IsAdaptiveRelativeErrorTester.toNonAdaptive {n s q : ℕ}
    {T : PMF (DetAdaptiveTester n s q)} {C : (BitString n → Bool) → Prop} {ε p : ℝ}
    (hT : IsAdaptiveRelativeErrorTester T C ε p) :
    IsRelativeErrorTester (T.map DetAdaptiveTester.toNonAdaptive) C ε p where
  accept f hf hCf := by
    have heq : nonAdaptiveAcceptProb (T.map DetAdaptiveTester.toNonAdaptive) f hf =
        adaptiveAcceptProb T f hf := by
      simp only [nonAdaptiveAcceptProb, adaptiveAcceptProb, PMF.bind_map, Function.comp_def]
      refine congrArg (fun k => (T.bind k true).toReal) ?_
      funext A; congr 1; funext u
      exact A.eval_toNonAdaptive f u
    rw [heq]; exact hT.accept f hf hCf
  reject f hf hfar := by
    have heq : nonAdaptiveAcceptProb (T.map DetAdaptiveTester.toNonAdaptive) f hf =
        adaptiveAcceptProb T f hf := by
      simp only [nonAdaptiveAcceptProb, adaptiveAcceptProb, PMF.bind_map, Function.comp_def]
      refine congrArg (fun k => (T.bind k true).toReal) ?_
      funext A; congr 1; funext u
      exact A.eval_toNonAdaptive f u
    rw [heq]; exact hT.reject f hf hfar

/-! ### Lower-Bound Parameters (`sections/Boolean-lower-bound.tex:48-66, 109, 742`) -/

/-- `δ = 1 / (log₂ n)^2` (`sections/Boolean-lower-bound.tex:49`). -/
noncomputable def deltaParam (n : ℕ) : ℝ :=
  1 / (Real.logb 2 (n : ℝ)) ^ 2

/-- Even-integer radius `r = 2 ⌊n / (2 (log₂ n)^2)⌋` (`sections/Boolean-lower-bound.tex:49,64`). -/
noncomputable def radiusParam (n : ℕ) : ℕ :=
  2 * ⌊(n : ℝ) / (2 * (Real.logb 2 (n : ℝ)) ^ 2)⌋₊

/-- Sample budget `s = ⌊0.05 log₂ n / log₂ log₂ n⌋` (`sections/Boolean-lower-bound.tex:50`). -/
noncomputable def sampleParam (n : ℕ) : ℕ :=
  ⌊(0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))⌋₊

/-- Hyperplane count `t = ⌊10 log₂ s⌋` (`sections/Boolean-lower-bound.tex:109`). -/
noncomputable def hyperplaneParam (n : ℕ) : ℕ :=
  ⌊(10 : ℝ) * Real.logb 2 (sampleParam n : ℝ)⌋₊

/-- Non-adaptive query budget `q = ⌊n^{0.01}⌋` (`sections/Boolean-lower-bound.tex:742`). -/
noncomputable def queryParam (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (0.01 : ℝ)⌋₊

theorem radiusParam_even (n : ℕ) : Even (radiusParam n) :=
  ⟨_, by unfold radiusParam; ring⟩

theorem deltaParam_eq_inv_logb_sq (n : ℕ) :
    deltaParam n = 1 / (Real.logb 2 (n : ℝ)) ^ 2 := by rfl

theorem sampleParam_lt_add_one (n : ℕ) :
    (0.05 : ℝ) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) <
      (sampleParam n : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

theorem hyperplaneParam_lt_add_one (n : ℕ) :
    (10 : ℝ) * Real.logb 2 (sampleParam n : ℝ) < (hyperplaneParam n : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

theorem hyperplaneParam_le_exact {n : ℕ} (hs : 1 ≤ sampleParam n) :
    (hyperplaneParam n : ℝ) ≤ (10 : ℝ) * Real.logb 2 (sampleParam n : ℝ) := by
  unfold hyperplaneParam
  have hlog : 0 ≤ Real.logb 2 (sampleParam n : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hs)
  exact Nat.floor_le (by positivity)

theorem queryParam_le_rpow (n : ℕ) : (queryParam n : ℝ) ≤ (n : ℝ) ^ (0.01 : ℝ) := by
  exact Nat.floor_le (by positivity)

theorem queryParam_lt_add_one (n : ℕ) : (n : ℝ) ^ (0.01 : ℝ) < (queryParam n : ℝ) + 1 := by
  exact Nat.lt_floor_add_one _

theorem deltaParam_pos {n : ℕ} (hn : 2 ≤ n) : 0 < deltaParam n := by
  unfold deltaParam
  have hlog : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  positivity

theorem radiusParam_le_deltaParam_mul (n : ℕ) :
    (radiusParam n : ℝ) ≤ deltaParam n * (n : ℝ) := by
  unfold radiusParam deltaParam
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hlog : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
    have hfl : (⌊(n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2)⌋₊ : ℝ) ≤
        (n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2) := Nat.floor_le (by positivity)
    push_cast
    calc (2 : ℝ) * (⌊(n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2)⌋₊ : ℝ)
        ≤ 2 * ((n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2)) := by gcongr
      _ = 1 / Real.logb 2 (n : ℝ) ^ 2 * (n : ℝ) := by field_simp

theorem deltaParam_mul_sub_two_lt_radiusParam {n : ℕ} (hn : 2 ≤ n) :
    deltaParam n * (n : ℝ) - 2 < (radiusParam n : ℝ) := by
  unfold radiusParam deltaParam
  have hlog : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hfl : (n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2) - 1 <
      (⌊(n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2))]
  push_cast
  have hmul : 2 * ((n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2) - 1) <
      2 * (⌊(n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2)⌋₊ : ℝ) := by linarith
  calc 1 / Real.logb 2 (n : ℝ) ^ 2 * (n : ℝ) - 2
      = 2 * ((n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2) - 1) := by field_simp
    _ < 2 * (⌊(n : ℝ) / (2 * Real.logb 2 (n : ℝ) ^ 2)⌋₊ : ℝ) := hmul

theorem sampleParam_le_exact {n : ℕ} (hn : 4 ≤ n) :
    (sampleParam n : ℝ) ≤ (0.05 : ℝ) * Real.logb 2 (n : ℝ) /
      Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  unfold sampleParam
  have hlog : 2 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [this]; exact_mod_cast hn
  have hloglog : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  exact Nat.floor_le (by positivity)

/-- Key parameter identity `δ^s ≥ n^{-0.1}` (`sections/Boolean-lower-bound.tex:56`). -/
theorem deltaParam_pow_sampleParam_ge {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ (-0.1 : ℝ) ≤ (deltaParam n) ^ (sampleParam n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : 2 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [this]; exact_mod_cast hn
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hδ_pos : 0 < deltaParam n := deltaParam_pos (by omega)
  have hs_le := sampleParam_le_exact hn
  have hlogδ : Real.logb 2 (deltaParam n) = -2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    unfold deltaParam
    rw [one_div, Real.logb_inv, Real.logb_pow]
    ring
  have h1 : Real.logb 2 ((n : ℝ) ^ (-0.1 : ℝ)) ≤
    Real.logb 2 ((deltaParam n) ^ (sampleParam n)) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow, hlogδ]
    have hmul : (sampleParam n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
        0.05 * Real.logb 2 (n : ℝ) :=
      (le_div_iff₀ hloglog_pos).1 hs_le
    linarith
  rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hn_pos _)
    (pow_pos hδ_pos _)]
  exact h1

/-! ### The Yes- and No-Distributions (`sections/Boolean-lower-bound.tex:74-135`) -/

/-- A yes-function `f_z(x) = 1[ham(x, z) ≤ r]`, the indicator of the radius-`r` Hamming ball
centered at `z` (`sections/Boolean-lower-bound.tex:82-90`). -/
def yesFunction {n : ℕ} (z : BitString n) (r : ℕ) : BitString n → Bool :=
  fun x => decide (hammingDist x z ≤ r)

@[simp]
theorem yesFunction_apply {n : ℕ} (z : BitString n) (r : ℕ) (x : BitString n) :
    yesFunction z r x = decide (hammingDist x z ≤ r) := by rfl

theorem satisfyingSet_yesFunction {n : ℕ} (z : BitString n) (r : ℕ) :
    satisfyingSet (yesFunction z r) = hammingBall z r := by
  ext x; simp [mem_satisfyingSet, mem_hammingBall, yesFunction]

theorem yesFunction_satisfyingSet_nonempty {n : ℕ} (z : BitString n) (r : ℕ) :
    (satisfyingSet (yesFunction z r)).Nonempty := by
  rw [satisfyingSet_yesFunction]; exact hammingBall_nonempty z r

theorem yesFunction_comp_xor {n : ℕ} (z w : BitString n) (r : ℕ) :
    (fun x => yesFunction z r (xorBitString x w)) = yesFunction (xorBitString z w) r := by
  funext x
  simp only [yesFunction]
  rw [← hammingDist_xorBitString_right x (xorBitString z w) w, xorBitString_cancel_right]

/-- Every yes-function is a halfspace (linear threshold function)
(`sections/Boolean-lower-bound.tex:92-93`). -/
theorem isHalfspace_yesFunction {n : ℕ} (z : BitString n) (r : ℕ) :
    IsHalfspace (yesFunction z r) := by
  let a : Fin n → ℝ := fun i => if z i then 1 else -1
  let θ : ℝ := ((#{i : Fin n | z i = true} : ℕ) : ℝ) - (r : ℝ)
  refine ⟨a, θ, fun x => ?_⟩
  simp only [yesFunction, Cslib.Circuits.Boolean.WeightedThreshold.ltfEval, a, θ]
  have hham : (hammingDist x z : ℝ) =
      ((#{i : Fin n | z i = true} : ℕ) : ℝ) -
        ∑ i : Fin n, (if z i then (1 : ℝ) else -1) * ((x i).toNat : ℝ) := by
    simp only [hammingDist, card_filter, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> cases z i <;> simp
  congr 1
  rw [← Nat.cast_le (α := ℝ)]
  exact propext (by constructor <;> intro h <;> linarith)

/-- The yes-distribution `D_yes`: draw `z ~ {0, 1}^n` uniformly and output `f_z`. -/
noncomputable def yesDist (n r : ℕ) : PMF (BitString n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (BitString n)).map (fun z => yesFunction z r)

theorem yesDist_eq_map (n r : ℕ) :
    yesDist n r =
      (Cslib.Probability.PMF.uniformOfFintype (BitString n)).map (fun z => yesFunction z r) := by
  rfl

theorem mem_support_yesDist_iff {n r : ℕ} {f : BitString n → Bool} :
    f ∈ (yesDist n r).support ↔ ∃ z : BitString n, f = yesFunction z r := by
  rw [yesDist, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-- Signed inner product `ζ · x` for `ζ ∈ {±1}^n` (encoded by `true ↦ 1, false ↦ -1`) and
`x ∈ {0, 1}^n` (`sections/Boolean-lower-bound.tex:115-120`). -/
def rademacherDot {n : ℕ} (ζ x : BitString n) : ℤ :=
  ∑ i : Fin n, if x i then (if ζ i then (1 : ℤ) else -1) else 0

theorem rademacherDot_eq_sum {n : ℕ} (ζ x : BitString n) :
    rademacherDot ζ x = ∑ i : Fin n, if x i then (if ζ i then (1 : ℤ) else -1) else 0 := by rfl

theorem rademacherDot_eq_sum_bitSupport {n : ℕ} (ζ x : BitString n) :
    rademacherDot ζ x = ∑ i ∈ bitSupport x, if ζ i then (1 : ℤ) else -1 := by
  simp only [rademacherDot, bitSupport, ← sum_filter]

theorem rademacherDot_eq_sub {n : ℕ} (ζ x : BitString n) :
    rademacherDot ζ x =
      (#{i : Fin n | x i = true ∧ ζ i = true} : ℤ) -
        (#{i : Fin n | x i = true ∧ ζ i = false} : ℤ) := by
  simp only [rademacherDot, card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases ζ i <;> simp

/-- The partition index `b̄(x) ∈ {0, 1}^t` determined by `t` hyperplanes `ζ^1, ..., ζ^t`
(`sections/Boolean-lower-bound.tex:113-116`). -/
def partitionIndex {n t : ℕ} (z : BitString n) (ζs : Fin t → BitString n)
    (x : BitString n) : BitString t :=
  fun i => decide (0 ≤ rademacherDot (ζs i) (xorBitString x z))

theorem partitionIndex_apply {n t : ℕ} (z : BitString n) (ζs : Fin t → BitString n)
    (x : BitString n) (i : Fin t) :
    partitionIndex z ζs x i = decide (0 ≤ rademacherDot (ζs i) (xorBitString x z)) := by rfl

/-- A no-function `g_{z, ζs, a}`: agrees with `f_z` outside `Sphere_r(z)` and labels each piece
of the hyperplane partition of `Sphere_r(z)` by the bit `a b̄`
(`sections/Boolean-lower-bound.tex:124-133`). -/
def noFunction {n t : ℕ} (z : BitString n) (ζs : Fin t → BitString n)
    (a : BitString t → Bool) (r : ℕ) : BitString n → Bool :=
  fun x =>
    if hammingDist x z < r then true
    else if r < hammingDist x z then false
    else a (partitionIndex z ζs x)

theorem noFunction_of_lt {n t : ℕ} {z : BitString n} {ζs : Fin t → BitString n}
    {a : BitString t → Bool} {r : ℕ} {x : BitString n} (h : hammingDist x z < r) :
    noFunction z ζs a r x = true := by
  simp [noFunction, h]

theorem noFunction_of_gt {n t : ℕ} {z : BitString n} {ζs : Fin t → BitString n}
    {a : BitString t → Bool} {r : ℕ} {x : BitString n} (h : r < hammingDist x z) :
    noFunction z ζs a r x = false := by
  have hnot : ¬ hammingDist x z < r := by omega
  simp [noFunction, hnot, h]

theorem noFunction_of_eq {n t : ℕ} {z : BitString n} {ζs : Fin t → BitString n}
    {a : BitString t → Bool} {r : ℕ} {x : BitString n} (h : hammingDist x z = r) :
    noFunction z ζs a r x = a (partitionIndex z ζs x) := by
  simp [noFunction, h]

theorem noFunction_satisfyingSet_subset_hammingBall {n t : ℕ} (z : BitString n)
    (ζs : Fin t → BitString n) (a : BitString t → Bool) (r : ℕ) :
    satisfyingSet (noFunction z ζs a r) ⊆ hammingBall z r := by
  intro x hx
  rw [mem_satisfyingSet] at hx
  rw [mem_hammingBall]
  by_contra hgt
  have := noFunction_of_gt (z := z) (ζs := ζs) (a := a) (Nat.lt_of_not_ge hgt)
  rw [this] at hx
  exact Bool.noConfusion hx

theorem noFunction_satisfyingSet_nonempty {n t : ℕ} (z : BitString n)
    (ζs : Fin t → BitString n) (a : BitString t → Bool) {r : ℕ} (hr : 1 ≤ r) :
    (satisfyingSet (noFunction z ζs a r)).Nonempty := by
  refine ⟨z, mem_satisfyingSet.2 ?_⟩
  exact noFunction_of_lt (by rw [hammingDist_self]; omega)

theorem noFunction_comp_xor {n t : ℕ} (z w : BitString n) (ζs : Fin t → BitString n)
    (a : BitString t → Bool) (r : ℕ) :
    (fun x => noFunction z ζs a r (xorBitString x w)) =
      noFunction (xorBitString z w) ζs a r := by
  funext x
  have hham : hammingDist (xorBitString x w) z = hammingDist x (xorBitString z w) := by
    rw [← hammingDist_xorBitString_right (xorBitString x w) z w, xorBitString_cancel_right]
  have hpart : partitionIndex z ζs (xorBitString x w) =
      partitionIndex (xorBitString z w) ζs x := by
    funext i
    simp only [partitionIndex]
    rw [xorBitString_assoc, xorBitString_comm w z]
  simp only [noFunction, hham, hpart]

/-- The no-distribution `D_no`: independently sample `z ~ {0, 1}^n`, `ζ^1, ..., ζ^t ~ {±1}^n`,
and `a ~ {0, 1}^{{0, 1}^t}`, and return `g_{z, ζs, a}`
(`sections/Boolean-lower-bound.tex:101-135`). -/
noncomputable def noDist (n r t : ℕ) : PMF (BitString n → Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (BitString n)).bind fun z =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).bind fun ζs =>
      (Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).map fun a =>
        noFunction z ζs a r

theorem noDist_eq_bind (n r t : ℕ) :
    noDist n r t =
      (Cslib.Probability.PMF.uniformOfFintype (BitString n)).bind fun z =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin t → BitString n)).bind fun ζs =>
          (Cslib.Probability.PMF.uniformOfFintype (BitString t → Bool)).map fun a =>
            noFunction z ζs a r := by rfl

theorem mem_support_noDist_iff {n r t : ℕ} {f : BitString n → Bool} :
    f ∈ (noDist n r t).support ↔
      ∃ (z : BitString n) (ζs : Fin t → BitString n) (a : BitString t → Bool),
        f = noFunction z ζs a r := by
  simp only [noDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨z, _, ζs, _, a, _, rfl⟩; exact ⟨z, ζs, a, rfl⟩
  · rintro ⟨z, ζs, a, rfl⟩
    have hunif : ∀ (α : Type) [Fintype α] [Nonempty α] (x : α),
        x ∈ (Cslib.Probability.PMF.uniformOfFintype α).support := fun _ _ _ x => by
      rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    exact ⟨z, hunif _ z, ζs, hunif _ ζs, a, hunif _ a, rfl⟩

end Papers.arxiv_2511_06171

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Lifting for Arbitrary
   Gadgets", arXiv:2503.24351, https://arxiv.org/abs/2503.24351. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Preliminaries, and Protocol Rebalancing for `arXiv:2503.24351`

This module defines the composed function `f ∘ g` (`composeGadget`), the `n`-fold direct sum
`g^n` (`repeatGadget`), two-sided monochromatic rectangle covers and cover number `C(F)`
(`IsMonoCover`, `monoCoverNumber`), and base-2 KL-divergence (`klDivBits`), reusing the canonical
`Cslib` / `CslibFrontier` carriers (`Cslib.BooleanFunction`, `Cslib.BitString.sensitivity`,
`Cslib.QueryComplexity.degree`, `Cslib.DecisionTree.complexity`, `Cslib.Communication.Protocol`,
`Cslib.Communication.communicationMatrix`, and `Cslib.Probability.PMF.entropy`).

It also establishes all preliminary facts from Sections 1–2 of Siddharth Iyer, *Lifting for
Arbitrary Gadgets* (`arXiv:2503.24351`):
- `eq_dt_all`, `eq_deg_sens`, `eq_deg_dt` (Equations (1)–(3)),
- `ecomplexityFun_composeGadget_le_complexity_mul` (`D(f ∘ g) ≤ DT(f) · D(g)`),
- `fact_entropy_upper_bound`, `entropy_chain_rule`, `conditionalEntropy_le_entropy`,
  `claim_kl_nonneg` (Fact 7, Equation (5), Fact 9),
- `fact_rank_subadd`, `fact_log_rank` (Facts 10–11), and
- `protocol_rebalance_depth_le`, `fact_rebalancing` (Fact 12).
-/

public section

namespace Papers.arxiv_2503_24351

open Cslib Cslib.Communication Cslib.Probability

/-! ## 1. Composed Functions, Direct Sums, and Monochromatic Rectangle Covers -/

/-- Composition `f ∘ g` of an outer Boolean function `f : {0,1}ⁿ → {0,1}` with an inner two-party
gadget `g : X × Y → {0,1}`: `(f ∘ g)(x, y) = f(g(x₁, y₁), …, g(xₙ, yₙ))`. -/
@[expose] def composeGadget {n : ℕ} {X Y : Type*} (f : BooleanFunction n) (g : X → Y → Bool) :
    (Fin n → X) → (Fin n → Y) → Bool :=
  fun x y ↦ f fun i ↦ g (x i) (y i)

/-- Pointwise evaluation of gadget composition `f ∘ g`. -/
theorem composeGadget_apply {n : ℕ} {X Y : Type*} (f : BooleanFunction n) (g : X → Y → Bool)
    (x : Fin n → X) (y : Fin n → Y) :
    composeGadget f g x y = f fun i ↦ g (x i) (y i) :=
  rfl

/-- The `n`-fold direct-sum function `gⁿ : Xⁿ × Yⁿ → {0,1}ⁿ`, evaluating `g` independently in each
of `n` coordinates. -/
@[expose] def repeatGadget (n : ℕ) {X Y : Type*} (g : X → Y → Bool) :
    (Fin n → X) → (Fin n → Y) → BitString n :=
  fun x y i ↦ g (x i) (y i)

/-- Coordinatewise evaluation of the `n`-fold direct-sum gadget `gⁿ`. -/
theorem repeatGadget_apply (n : ℕ) {X Y : Type*} (g : X → Y → Bool)
    (x : Fin n → X) (y : Fin n → Y) (i : Fin n) :
    repeatGadget n g x y i = g (x i) (y i) :=
  rfl

/-- A combinatorial rectangle `A × B ⊆ X × Y` is monochromatic for `F : X → Y → Z` when `F` is
constant on `A × B`. -/
@[expose] def IsMonoRect {X Y Z : Type*} (F : X → Y → Z) (A : Set X) (B : Set Y) : Prop :=
  ∃ z : Z, ∀ x ∈ A, ∀ y ∈ B, F x y = z

/-- Finite-set version of monochromaticity for `A : Finset X` and `B : Finset Y`. -/
@[expose] def IsMonoFinRect {X Y Z : Type*} (F : X → Y → Z) (A : Finset X) (B : Finset Y) :
    Prop :=
  ∃ z : Z, ∀ x ∈ A, ∀ y ∈ B, F x y = z

/-- A family `C : κ → Set X × Set Y` is a (two-sided) monochromatic rectangle cover of
`F : X → Y → Z` when every rectangle in `C` is monochromatic for `F` and the union of `C` covers
all of `X × Y`. -/
@[expose] def IsMonoCover {X Y Z κ : Type*} (F : X → Y → Z) (C : κ → Set X × Set Y) : Prop :=
  (∀ w, IsMonoRect F (C w).1 (C w).2) ∧ ∀ x : X, ∀ y : Y, ∃ w, x ∈ (C w).1 ∧ y ∈ (C w).2

/-- The two-sided monochromatic rectangle cover number `C(F)` of `F : X → Y → Z`: the smallest
number of monochromatic rectangles needed to cover `X × Y`, or `⊤` if no finite cover exists. -/
noncomputable def monoCoverNumber {X Y Z : Type*} (F : X → Y → Z) : ℕ∞ :=
  ⨅ r : {r : ℕ // ∃ C : Fin r → Set X × Set Y, IsMonoCover F C}, (r.1 : ℕ∞)

/-- Reindexing a monochromatic cover along an injection pads new indices with empty rectangles. -/
theorem IsMonoCover.of_embedding {X Y Z κ κ' : Type*} {F : X → Y → Z} [Nonempty Z]
    {C : κ → Set X × Set Y} (hC : IsMonoCover F C) (e : κ ↪ κ') :
    IsMonoCover F (Function.extend e C fun _ ↦ (∅, ∅)) := by
  classical
  obtain ⟨hmono, hcov⟩ := hC
  refine ⟨fun w' ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hw' : ∃ w, e w = w'
    · obtain ⟨w, rfl⟩ := hw'
      rw [e.injective.extend_apply]
      exact hmono w
    · rw [Function.extend_apply' _ _ _ hw']
      exact ⟨Classical.arbitrary Z, fun _ hx ↦ hx.elim⟩
  · obtain ⟨w, hxw, hyw⟩ := hcov x y
    refine ⟨e w, ?_, ?_⟩ <;> rwa [e.injective.extend_apply]

/-- A monochromatic cover indexed by a finite type `κ` bounds `monoCoverNumber F` by `|κ|`. -/
theorem IsMonoCover.monoCoverNumber_le {X Y Z κ : Type*} [Fintype κ] [Nonempty Z]
    {F : X → Y → Z} {C : κ → Set X × Set Y} (hC : IsMonoCover F C) :
    monoCoverNumber F ≤ Fintype.card κ := by
  classical
  exact ENat.iInf_subtype_natCast_le (d := id)
    ⟨_, hC.of_embedding (Fintype.equivFin κ).toEmbedding⟩

/-- Lower bounds on `monoCoverNumber F` correspond to lower bounds on every finite cover. -/
theorem le_monoCoverNumber_iff {X Y Z : Type*} {F : X → Y → Z} {c : ℕ∞} :
    c ≤ monoCoverNumber F ↔ ∀ r (C : Fin r → Set X × Set Y), IsMonoCover F C → c ≤ r :=
  (ENat.le_iInf_subtype_natCast_iff (d := id)).trans
    ⟨fun h r C hC ↦ h r ⟨C, hC⟩, fun h r ⟨C, hC⟩ ↦ h r C hC⟩

/-- `monoCoverNumber F ≤ r` iff `F` admits a monochromatic cover by `r` rectangles. -/
theorem monoCoverNumber_le_iff {X Y Z : Type*} [Nonempty Z] {F : X → Y → Z} {r : ℕ} :
    monoCoverNumber F ≤ r ↔ ∃ C : Fin r → Set X × Set Y, IsMonoCover F C := by
  classical
  exact (ENat.iInf_subtype_natCast_le_natCast_iff (d := id)).trans
    ⟨fun ⟨_, ⟨C, hC⟩, hsr⟩ ↦ ⟨_, hC.of_embedding (Fin.castLEEmb hsr)⟩,
      fun ⟨C, hC⟩ ↦ ⟨r, ⟨C, hC⟩, le_rfl⟩⟩

/-- Any deterministic protocol computing `F` induces a monochromatic rectangle cover of size
`p.leafCount`. -/
theorem monoCoverNumber_le_leafCount {X Y Z : Type*} [Nonempty Z] {F : X → Y → Z}
    (p : Protocol X Y Z) (hp : p.run = F) :
    monoCoverNumber F ≤ p.leafCount := by
  have hcov : IsMonoCover F (fun i : Fin p.leafCount ↦ (p.leafAlice i, p.leafBob i)) := by
    refine ⟨fun i ↦ ⟨p.leafOutput i, fun x hx y hy ↦ ?_⟩, fun x y ↦ ?_⟩
    · rw [← hp]
      exact p.run_eq_leafOutput hx hy
    · exact ⟨p.leaf x y, p.mem_leafAlice_leaf, p.mem_leafBob_leaf⟩
  simpa using hcov.monoCoverNumber_le

/-- `C(F) ≤ 2 ^ D(F)` for every protocol computing `F` (in `ℕ∞`). -/
theorem monoCoverNumber_le_two_pow_of_run {X Y Z : Type*} [Nonempty Z] {F : X → Y → Z}
    (p : Protocol X Y Z) (hp : p.run = F) :
    monoCoverNumber F ≤ (2 ^ p.depth : ℕ) :=
  (monoCoverNumber_le_leafCount p hp).trans (Nat.cast_le.mpr p.leafCount_le_two_pow_depth)

/-- On finite input types with nonempty output type, `monoCoverNumber F` is finite. -/
theorem monoCoverNumber_ne_top {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    (F : X → Y → Z) : monoCoverNumber F ≠ ⊤ := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hcov : IsMonoCover F (fun xy : X × Y ↦ ({xy.1}, {xy.2})) := by
    refine ⟨fun ⟨x₀, y₀⟩ ↦ ⟨F x₀ y₀, fun x hx y hy ↦ ?_⟩, fun x y ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    · exact ⟨(x, y), rfl, rfl⟩
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov.monoCoverNumber_le

/-- On nonempty domains, every monochromatic cover has at least one rectangle. -/
theorem one_le_monoCoverNumber {X Y Z : Type*} [Nonempty X] [Nonempty Y] (F : X → Y → Z) :
    (1 : ℕ∞) ≤ monoCoverNumber F := by
  rw [le_monoCoverNumber_iff]
  intro r C hC
  obtain ⟨w, _, _⟩ := hC.2 (Classical.arbitrary X) (Classical.arbitrary Y)
  exact_mod_cast Nat.succ_le_of_lt (Fin.pos w)

/-- Precomposing inputs cannot increase `monoCoverNumber`. -/
theorem monoCoverNumber_comap_le {X Y X' Y' Z : Type*} [Nonempty Z]
    (F : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    monoCoverNumber (fun x' y' ↦ F (a x') (b y')) ≤ monoCoverNumber F := by
  rw [le_monoCoverNumber_iff]
  intro r C hC
  have hC' : IsMonoCover (fun x' y' ↦ F (a x') (b y'))
      (fun i : Fin r ↦ (a ⁻¹' (C i).1, b ⁻¹' (C i).2)) := by
    refine ⟨fun i ↦ ?_, fun x' y' ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hC.1 i
      exact ⟨z, fun x' hx' y' hy' ↦ hz (a x') hx' (b y') hy'⟩
    · obtain ⟨i, hx, hy⟩ := hC.2 (a x') (b y')
      exact ⟨i, hx, hy⟩
  simpa using hC'.monoCoverNumber_le

/-- On finite input types with nonempty codomain, `Protocol.ecomplexityFun F` is finite. -/
theorem ecomplexityFun_ne_top {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    (F : X → Y → Z) : Protocol.ecomplexityFun F ≠ ⊤ := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let kX := Nat.clog 2 (Fintype.card X)
  let kY := Nat.clog 2 (Fintype.card Y)
  let encode (k n : ℕ) (i : Fin n) : BitString k := fun j ↦ i.val.testBit j.val
  have henc_inj : ∀ (k n : ℕ), n ≤ 2 ^ k → Function.Injective (encode k n) := by
    intro k n hle i₁ i₂ h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · exact congrFun h ⟨j, hj⟩
    · have h1 : i₁.val < 2 ^ j :=
        lt_of_lt_of_le i₁.isLt (hle.trans (Nat.pow_le_pow_right (by omega) (not_lt.mp hj)))
      have h2 : i₂.val < 2 ^ j :=
        lt_of_lt_of_le i₂.isLt (hle.trans (Nat.pow_le_pow_right (by omega) (not_lt.mp hj)))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hX_inj : Function.Injective (fun x : X ↦ encode kX (Fintype.card X) (eX x)) :=
    (henc_inj kX (Fintype.card X) (Nat.le_pow_clog (by omega) _)).comp eX.injective
  have hY_inj : Function.Injective (fun y : Y ↦ encode kY (Fintype.card Y) (eY y)) :=
    (henc_inj kY (Fintype.card Y) (Nat.le_pow_clog (by omega) _)).comp eY.injective
  let decode (bx : BitString kX) (by_ : BitString kY) : Z :=
    if hx : ∃ x : X, encode kX (Fintype.card X) (eX x) = bx then
      if hy : ∃ y : Y, encode kY (Fintype.card Y) (eY y) = by_ then
        F hx.choose hy.choose
      else Classical.arbitrary Z
    else Classical.arbitrary Z
  let p : Protocol X Y Z :=
    Protocol.aliceSend kX (fun x ↦ encode kX (Fintype.card X) (eX x)) fun bx ↦
      Protocol.bobSend kY (fun y ↦ encode kY (Fintype.card Y) (eY y)) fun by_ ↦
        .output (decode bx by_)
  have hrun : p.run = F := by
    funext x y
    simp only [p, Protocol.run_aliceSend, Protocol.run_bobSend, Protocol.run_output, decode]
    have hx : ∃ x' : X, encode kX (Fintype.card X) (eX x') =
        encode kX (Fintype.card X) (eX x) := ⟨x, rfl⟩
    have hy : ∃ y' : Y, encode kY (Fintype.card Y) (eY y') =
        encode kY (Fintype.card Y) (eY y) := ⟨y, rfl⟩
    rw [dite_eq_left hx, dite_eq_left hy, hX_inj hx.choose_spec, hY_inj hy.choose_spec]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (Protocol.ecomplexityFun_le_depth hrun)

/-- On finite domains, there is a deterministic protocol computing `F` of depth exactly
`(Protocol.ecomplexityFun F).toNat`. -/
theorem exists_protocol_depth_eq_toNat {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    (F : X → Y → Z) :
    ∃ p : Protocol X Y Z, p.run = F ∧ p.depth = (Protocol.ecomplexityFun F).toNat := by
  have hne := ecomplexityFun_ne_top F
  have hle : Protocol.ecomplexityFun F ≤ ((Protocol.ecomplexityFun F).toNat : ℕ) := by
    rw [ENat.natCast_toNat hne]
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.mp hle
  have hge : (Protocol.ecomplexityFun F).toNat ≤ p.depth := by
    have h := Protocol.ecomplexityFun_le_depth hp
    rw [← ENat.natCast_toNat hne] at h
    exact Nat.cast_le.mp h
  exact ⟨p, hp, le_antisymm hd hge⟩

/-- For finite domains, `log₂ C(F) ≤ D(F)`. -/
theorem logb_monoCoverNumber_le_ecomplexityFun {X Y Z : Type*} [Finite X] [Finite Y]
    [Nonempty Z] (F : X → Y → Z) :
    Real.logb 2 ((monoCoverNumber F).toNat : ℝ) ≤ ((Protocol.ecomplexityFun F).toNat : ℝ) := by
  obtain ⟨p, hp, hdepth⟩ := exists_protocol_depth_eq_toNat F
  have hC_ne : monoCoverNumber F ≠ ⊤ := monoCoverNumber_ne_top F
  have hC_le : (monoCoverNumber F).toNat ≤ 2 ^ p.depth := by
    have h := monoCoverNumber_le_two_pow_of_run p hp
    rw [← ENat.natCast_toNat hC_ne] at h
    exact Nat.cast_le.mp h
  by_cases hC0 : (monoCoverNumber F).toNat = 0
  · simp [hC0]
  · have hCpos : (0 : ℝ) < ((monoCoverNumber F).toNat : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hC0
    have hC_r : ((monoCoverNumber F).toNat : ℝ) ≤ (2 : ℝ) ^ p.depth := by
      exact_mod_cast hC_le
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hCpos hC_r
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, hdepth] at hlog
    exact hlog

/-- For a Boolean function `F : X → Y → Bool`, the two-sided cover number `C(F)` equals the sum of
its `0`-cover number and `1`-cover number (`Nondeterministic.coverNumberFun`). -/
theorem monoCoverNumber_eq_coverNumberFun_add {X Y : Type*} [Finite X] [Finite Y]
    (F : X → Y → Bool) :
    monoCoverNumber F =
      Nondeterministic.coverNumberFun false F Set.univ Set.univ +
      Nondeterministic.coverNumberFun true F Set.univ Set.univ := by
  classical
  apply le_antisymm
  · have hcov_ne : ∀ z : Bool, Nondeterministic.coverNumberFun z F Set.univ Set.univ ≠ ⊤ := by
      intro z
      obtain ⟨p, hp, _⟩ := exists_protocol_depth_eq_toNat F
      have hsol : p.Solves (fun x y b ↦ F x y = b) Set.univ Set.univ :=
        Protocol.solves_univ_iff.mpr hp
      have hhas := hsol.hasCover z
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (Nondeterministic.hasCover_iff_coverNumber_le.mp hhas)
    set r₀ := (Nondeterministic.coverNumberFun false F Set.univ Set.univ).toNat
    set r₁ := (Nondeterministic.coverNumberFun true F Set.univ Set.univ).toNat
    have hr₀ : Nondeterministic.coverNumberFun false F Set.univ Set.univ = r₀ :=
      (ENat.natCast_toNat (hcov_ne false)).symm
    have hr₁ : Nondeterministic.coverNumberFun true F Set.univ Set.univ = r₁ :=
      (ENat.natCast_toNat (hcov_ne true)).symm
    obtain ⟨C₀, hC₀⟩ := Nondeterministic.coverNumberFun_le_iff.mp hr₀.le
    obtain ⟨C₁, hC₁⟩ := Nondeterministic.coverNumberFun_le_iff.mp hr₁.le
    let C : Fin r₀ ⊕ Fin r₁ → Set X × Set Y := Sum.elim C₀ C₁
    have hC : IsMonoCover F C := by
      refine ⟨fun w ↦ ?_, fun x y ↦ ?_⟩
      · cases w with
        | inl i => exact ⟨false, fun x hx y hy ↦ hC₀.1 i x trivial hx y trivial hy⟩
        | inr j => exact ⟨true, fun x hx y hy ↦ hC₁.1 j x trivial hx y trivial hy⟩
      · cases hxy : F x y
        · obtain ⟨i, hxi, hyi⟩ := hC₀.2 x trivial y trivial (by simp [hxy])
          exact ⟨Sum.inl i, hxi, hyi⟩
        · obtain ⟨j, hxj, hyj⟩ := hC₁.2 x trivial y trivial (by simp [hxy])
          exact ⟨Sum.inr j, hxj, hyj⟩
    have hle := hC.monoCoverNumber_le
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
    rw [hr₀, hr₁]
    exact_mod_cast hle
  · rw [le_monoCoverNumber_iff]
    intro r C hC
    let S₀ : Finset (Fin r) :=
      Finset.univ.filter fun i ↦ ∀ x ∈ (C i).1, ∀ y ∈ (C i).2, F x y = false
    let S₁ : Finset (Fin r) := Finset.univ \ S₀
    have hC₀ : Nondeterministic.IsCover false (fun x y b ↦ F x y = b) Set.univ Set.univ
        (fun i : S₀ ↦ C i.1) := by
      refine ⟨fun i x _ hx y _ hy ↦ (Finset.mem_filter.mp i.2).2 x hx y hy,
        fun x _ y _ hnot ↦ ?_⟩
      have hF : F x y = false := Bool.eq_false_iff.mpr hnot
      obtain ⟨i, hxi, hyi⟩ := hC.2 x y
      obtain ⟨z, hz⟩ := hC.1 i
      have hzf : z = false := (hz x hxi y hyi).symm.trans hF
      have hiS₀ : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun x' hx' y' hy' ↦
        (hz x' hx' y' hy').trans hzf⟩
      exact ⟨⟨i, hiS₀⟩, hxi, hyi⟩
    have hC₁ : Nondeterministic.IsCover true (fun x y b ↦ F x y = b) Set.univ Set.univ
        (fun i : S₁ ↦ C i.1) := by
      refine ⟨fun i x _ hx y _ hy ↦ ?_, fun x _ y _ hnot ↦ ?_⟩
      · have hnotS₀ : i.1 ∉ S₀ := (Finset.mem_sdiff.mp i.2).2
        obtain ⟨z, hz⟩ := hC.1 i.1
        cases z
        · exfalso
          exact hnotS₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, hz⟩)
        · exact hz x hx y hy
      · have hF : F x y = true := by
          cases h : F x y
          · exact absurd h hnot
          · rfl
        obtain ⟨i, hxi, hyi⟩ := hC.2 x y
        have hiS₁ : i ∈ S₁ := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hi0 ↦ ?_⟩
          have h0 := (Finset.mem_filter.mp hi0).2 x hxi y hyi
          rw [hF] at h0
          cases h0
        exact ⟨⟨i, hiS₁⟩, hxi, hyi⟩
    have hle₀ := hC₀.coverNumberFun_le
    have hle₁ := hC₁.coverNumberFun_le
    have hcard : Fintype.card S₀ + Fintype.card S₁ = r := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S₀),
        Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ S₀
      rw [Fintype.card_fin] at this
      omega
    calc
      Nondeterministic.coverNumberFun false F Set.univ Set.univ +
          Nondeterministic.coverNumberFun true F Set.univ Set.univ
        ≤ (Fintype.card S₀ : ℕ∞) + (Fintype.card S₁ : ℕ∞) := add_le_add hle₀ hle₁
      _ = ((Fintype.card S₀ + Fintype.card S₁ : ℕ) : ℕ∞) := by norm_cast
      _ = (r : ℕ∞) := by rw [hcard]

/-- Extract an explicit finite monochromatic cover of `F` of size at most
`(monoCoverNumber F).toNat`. -/
theorem exists_monoFinRect_cover_of_monoCoverNumber {X Y Z : Type*} [Finite X] [Finite Y]
    [Nonempty Z] (F : X → Y → Z) :
    ∃ Cover : Finset (Finset X × Finset Y),
      Cover.card ≤ (monoCoverNumber F).toNat ∧
      (∀ x : X, ∀ y : Y, ∃ R ∈ Cover, x ∈ R.1 ∧ y ∈ R.2) ∧
      ∀ R ∈ Cover, IsMonoFinRect F R.1 R.2 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hne : monoCoverNumber F ≠ ⊤ := monoCoverNumber_ne_top F
  have hle : monoCoverNumber F ≤ ((monoCoverNumber F).toNat : ℕ) := by
    rw [ENat.natCast_toNat hne]
  obtain ⟨C, hmono, hcov⟩ := monoCoverNumber_le_iff.mp hle
  let mkRect : Fin (monoCoverNumber F).toNat → Finset X × Finset Y := fun i ↦
    (Finset.univ.filter fun x ↦ x ∈ (C i).1, Finset.univ.filter fun y ↦ y ∈ (C i).2)
  refine ⟨Finset.univ.image mkRect, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro x y
    obtain ⟨i, hxi, hyi⟩ := hcov x y
    exact ⟨mkRect i, Finset.mem_image_of_mem mkRect (Finset.mem_univ i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyi⟩⟩
  · intro R hR
    rcases Finset.mem_image.mp hR with ⟨i, _, rfl⟩
    obtain ⟨z, hz⟩ := hmono i
    refine ⟨z, fun x hx y hy ↦ ?_⟩
    exact hz x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2

/-! ## 2. Preliminaries: Entropy, KL-Divergence, Matrix Rank, and Query Measures -/

/-- Base-2 Kullback–Leibler divergence `D(p ‖ q) = ∑ a, p(a) · log₂(p(a) / q(a))` of two finite
probability distributions. -/
noncomputable def klDivBits {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  (∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2

/-- Express `klDivBits` directly as a sum using `Real.logb 2`. -/
theorem klDivBits_eq_sum_logb {α : Type*} [Fintype α] (p q : PMF α) :
    klDivBits p q = ∑ a : α, (p a).toReal * Real.logb 2 ((p a).toReal / (q a).toReal) := by
  unfold klDivBits
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

/-- **Fact 7** (`arXiv:2503.24351`, Section 2): for a finite-support
distribution `p`, `H(p) ≤ log₂ |supp(p)|`, with equality when `p` is uniform on a nonempty finite
set `s`. -/
theorem fact_entropy_upper_bound {α : Type*} [Finite α] (p : PMF α) (s : Finset α)
    (hs : p.support ⊆ (s : Set α)) :
    PMF.entropy p ≤ Real.logb 2 (s.card : ℝ) ∧
      ∀ (hne : s.Nonempty), PMF.entropy (PMF.uniformOfFinset s hne) = Real.logb 2 (s.card : ℝ) :=
  ⟨PMF.entropy_le_logb_card_of_support_subset p hs, fun hne ↦ PMF.entropy_uniformOfFinset s hne⟩

/-- **Chain rule for entropy** (`arXiv:2503.24351`, Equation (5)):
`H(A, B) = H(A) + H(B | A)`. -/
theorem entropy_chain_rule {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    PMF.entropy joint = PMF.entropy (joint.map Prod.fst) + PMF.conditionalEntropy joint := by
  rw [PMF.conditionalEntropy]
  ring

/-- Conditioning reduces entropy (`arXiv:2503.24351`, Section 2): `H(B | A) ≤ H(B)`. -/
theorem conditionalEntropy_le_entropy {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    PMF.conditionalEntropy joint ≤ PMF.entropy (joint.map Prod.snd) :=
  PMF.conditionalEntropy_le_entropy_map_snd joint

/-- **Fact 9** (`arXiv:2503.24351`, Section 2): `D(p ‖ q) ≥ 0` whenever
`supp(p) ⊆ supp(q)`. -/
theorem claim_kl_nonneg {α : Type*} [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ klDivBits p q :=
  div_nonneg (PMF.sum_mul_log_div_nonneg h) (Real.log_nonneg (by norm_num))

/-- **Fact 10** (`arXiv:2503.24351`, Section 2): matrix rank is subadditive over any
field `R`. -/
theorem fact_rank_subadd {R X Y : Type*} [Field R] [Fintype Y]
    (A₁ A₂ : Matrix X Y R) :
    (A₁ + A₂).rank ≤ A₁.rank + A₂.rank :=
  Matrix.rank_add_le A₁ A₂

/-- **Fact 11** (`arXiv:2503.24351`, Section 2): `⌈log₂ rk(g)⌉ ≤ D(g)` over any field
`R` (in particular `R = ℝ`). -/
theorem fact_log_rank (R : Type*) [Field R] {X Y : Type*} [Fintype Y] (g : X → Y → Bool) :
    (Nat.clog 2 (communicationMatrix R g).rank : ℕ∞) ≤ Protocol.ecomplexityFun g :=
  clog_rank_le_ecomplexity R g

/-- **Equation (1)** (`arXiv:2503.24351`, Section 1): both `deg(f)` and `s(f)` are at most
the decision-tree complexity `DT(f)`. -/
theorem eq_dt_all {n : ℕ} (f : BooleanFunction n) :
    QueryComplexity.degree f ≤ DecisionTree.complexity f ∧
      BitString.sensitivity f ≤ DecisionTree.complexity f := by
  refine ⟨DecisionTree.degree_le_complexity f, ?_⟩
  exact Finset.sup_le fun x _ ↦ DecisionTree.sensitivityAt_le_complexity f x

/-- **Equation (2)** (`arXiv:2503.24351`, Section 1):
`√deg(f) ≤ s(f) ≤ 2 · deg(f)²` (Huang; Nisan–Szegedy). -/
theorem eq_deg_sens {n : ℕ} (f : BooleanFunction n) :
    Real.sqrt (QueryComplexity.degree f : ℝ) ≤ (BitString.sensitivity f : ℝ) ∧
      BitString.sensitivity f ≤ 2 * QueryComplexity.degree f ^ 2 :=
  ⟨QueryComplexity.sqrt_degree_le_sensitivity f,
    (QueryComplexity.sensitivity_le_blockSensitivity f).trans
      (QueryComplexity.blockSensitivity_le_two_mul_degree_sq f)⟩

/-- **Equation (3)** (`arXiv:2503.24351`, Section 1): `DT(f) ≤ 2 · deg(f)³` (Midrijānis). -/
theorem eq_deg_dt {n : ℕ} (f : BooleanFunction n) :
    DecisionTree.complexity f ≤ 2 * QueryComplexity.degree f ^ 3 :=
  DecisionTree.complexity_le_two_mul_degree_pow_three f

/-- Simulate a decision tree `t` for `f` using a protocol `pg` for `g` at each queried
coordinate. -/
def simDecisionTree {n : ℕ} {X Y : Type*} (pg : Protocol X Y Bool) :
    DecisionTree (Fin n) Bool → Protocol (Fin n → X) (Fin n → Y) Bool
  | .leaf b => .output b
  | .node i t₀ t₁ =>
    (pg.comap (fun x ↦ x i) (fun y ↦ y i)).bind fun b ↦
      if b then simDecisionTree pg t₁ else simDecisionTree pg t₀

private theorem run_simDecisionTree {n : ℕ} {X Y : Type*} (pg : Protocol X Y Bool)
    {g : X → Y → Bool} (hpg : pg.run = g) :
    ∀ (t : DecisionTree (Fin n) Bool) (x : Fin n → X) (y : Fin n → Y),
      (simDecisionTree pg t).run x y = t.eval fun k ↦ g (x k) (y k) := by
  intro t
  induction t with
  | leaf b => intro x y; rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    intro x y
    simp only [simDecisionTree, Protocol.run_bind, Protocol.run_comap, hpg, DecisionTree.eval_node]
    cases g (x i) (y i)
    · simpa using ih₀ x y
    · simpa using ih₁ x y

private theorem depth_simDecisionTree_le {n : ℕ} {X Y : Type*} (pg : Protocol X Y Bool) :
    ∀ t : DecisionTree (Fin n) Bool, (simDecisionTree pg t).depth ≤ t.depth * pg.depth := by
  intro t
  induction t with
  | leaf _ => simp [simDecisionTree]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [simDecisionTree, DecisionTree.depth_node]
    have hb := Protocol.depth_bind_le (p := pg.comap (fun x ↦ x i) (fun y ↦ y i))
      (q := fun b ↦ if b then simDecisionTree pg t₁ else simDecisionTree pg t₀)
      (d := max t₀.depth t₁.depth * pg.depth) (fun b ↦ by
        cases b
        · exact ih₀.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
        · exact ih₁.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    rw [Protocol.depth_comap] at hb
    calc
      (simDecisionTree pg (.node i t₀ t₁)).depth
        ≤ pg.depth + max t₀.depth t₁.depth * pg.depth := hb
      _ = (max t₀.depth t₁.depth + 1) * pg.depth := by ring

/-- **Query-simulation upper bound** (`arXiv:2503.24351`, Section 1):
`D(f ∘ g) ≤ DT(f) · D(g)`. -/
theorem ecomplexityFun_composeGadget_le_complexity_mul {n : ℕ} {X Y : Type*}
    [Finite X] [Finite Y] (f : BooleanFunction n) (g : X → Y → Bool) :
    (Protocol.ecomplexityFun (composeGadget f g)).toNat ≤
      DecisionTree.complexity f * (Protocol.ecomplexityFun g).toNat := by
  obtain ⟨t, ht, htd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  obtain ⟨pg, hpg, hpgd⟩ := exists_protocol_depth_eq_toNat g
  have hrun : (simDecisionTree pg t).run = composeGadget f g := by
    funext x y
    rw [run_simDecisionTree pg hpg t x y, DecisionTree.computes_iff.mp ht]
    rfl
  have hle : Protocol.ecomplexityFun (composeGadget f g) ≤
      ((DecisionTree.complexity f * (Protocol.ecomplexityFun g).toNat : ℕ) : ℕ∞) := by
    refine (Protocol.ecomplexityFun_le_depth hrun).trans (Nat.cast_le.mpr ?_)
    exact (depth_simDecisionTree_le pg t).trans (by rw [htd, hpgd])
  rw [← ENat.natCast_toNat (ecomplexityFun_ne_top (composeGadget f g))] at hle
  exact Nat.cast_le.mp hle

/-! ## 3. Protocol Leaf-Set Rebalancing (Fact 12) -/

private theorem balanced_split_aux {X Y Z : Type*} (L : ℕ) (hL : 2 ≤ L) :
    ∀ p : Protocol X Y Z, 2 * L < 3 * p.leafCount →
      ∃ (cX : X → Bool) (cY : Y → Bool) (q pOut : Protocol X Y Z),
        (∀ x y, p.run x y = if cX x && cY y then q.run x y else pOut.run x y) ∧
        q.leafCount + pOut.leafCount = p.leafCount ∧
        L < 3 * q.leafCount ∧ 3 * q.leafCount ≤ 2 * L := by
  intro p hp
  induction p with
  | output out =>
    simp only [Protocol.leafCount_output] at hp
    omega
  | alice send lo hi ihlo ihhi =>
    have hleaf : (Protocol.alice send lo hi).leafCount = lo.leafCount + hi.leafCount := rfl
    by_cases hcmp : hi.leafCount ≤ lo.leafCount
    · have hlo_lower : L < 3 * lo.leafCount := by omega
      by_cases hlo_upper : 3 * lo.leafCount ≤ 2 * L
      · refine ⟨fun x ↦ !send x, fun _ ↦ true, lo, hi, ?_, rfl, hlo_lower, hlo_upper⟩
        intro x y
        cases hbx : send x <;> simp [Protocol.run_alice, hbx]
      · obtain ⟨cX, cY, q, loOut, hev, hsum, hQl, hQu⟩ := ihlo (Nat.lt_of_not_le hlo_upper)
        refine ⟨fun x ↦ !send x && cX x, cY, q, .alice send loOut hi, ?_, ?_, hQl, hQu⟩
        · intro x y
          cases hbx : send x <;> simp [Protocol.run_alice, hbx, hev]
        · simp only [Protocol.leafCount_alice]
          omega
    · have hhi_lower : L < 3 * hi.leafCount := by omega
      by_cases hhi_upper : 3 * hi.leafCount ≤ 2 * L
      · refine ⟨send, fun _ ↦ true, hi, lo, ?_, ?_, hhi_lower, hhi_upper⟩
        · intro x y
          cases hbx : send x <;> simp [Protocol.run_alice, hbx]
        · simp only [Protocol.leafCount_alice]; omega
      · obtain ⟨cX, cY, q, hiOut, hev, hsum, hQl, hQu⟩ := ihhi (Nat.lt_of_not_le hhi_upper)
        refine ⟨fun x ↦ send x && cX x, cY, q, .alice send lo hiOut, ?_, ?_, hQl, hQu⟩
        · intro x y
          cases hbx : send x <;> simp [Protocol.run_alice, hbx, hev]
        · simp only [Protocol.leafCount_alice]
          omega
  | bob send lo hi ihlo ihhi =>
    have hleaf : (Protocol.bob send lo hi).leafCount = lo.leafCount + hi.leafCount := rfl
    by_cases hcmp : hi.leafCount ≤ lo.leafCount
    · have hlo_lower : L < 3 * lo.leafCount := by omega
      by_cases hlo_upper : 3 * lo.leafCount ≤ 2 * L
      · refine ⟨fun _ ↦ true, fun y ↦ !send y, lo, hi, ?_, rfl, hlo_lower, hlo_upper⟩
        intro x y
        cases hby : send y <;> simp [Protocol.run_bob, hby]
      · obtain ⟨cX, cY, q, loOut, hev, hsum, hQl, hQu⟩ := ihlo (Nat.lt_of_not_le hlo_upper)
        refine ⟨cX, fun y ↦ !send y && cY y, q, .bob send loOut hi, ?_, ?_, hQl, hQu⟩
        · intro x y
          cases hby : send y <;> simp [Protocol.run_bob, hby, hev]
        · simp only [Protocol.leafCount_bob]
          omega
    · have hhi_lower : L < 3 * hi.leafCount := by omega
      by_cases hhi_upper : 3 * hi.leafCount ≤ 2 * L
      · refine ⟨fun _ ↦ true, send, hi, lo, ?_, ?_, hhi_lower, hhi_upper⟩
        · intro x y
          cases hby : send y <;> simp [Protocol.run_bob, hby]
        · simp only [Protocol.leafCount_bob]; omega
      · obtain ⟨cX, cY, q, hiOut, hev, hsum, hQl, hQu⟩ := ihhi (Nat.lt_of_not_le hhi_upper)
        refine ⟨cX, fun y ↦ send y && cY y, q, .bob send lo hiOut, ?_, ?_, hQl, hQu⟩
        · intro x y
          cases hby : send y <;> simp [Protocol.run_bob, hby, hev]
        · simp only [Protocol.leafCount_bob]
          omega

/-- Strong protocol rebalancing bound: any protocol `p` with `ℓ = p.leafCount` leaves can be
rebalanced to a semantically equivalent protocol `p'` of depth at most `2 · log_{3/2}(ℓ)`. -/
theorem protocol_rebalance_depth_le {X Y Z : Type*} (p : Protocol X Y Z) :
    ∃ p' : Protocol X Y Z, p'.run = p.run ∧
      (p'.depth : ℝ) ≤ 2 * Real.logb (3 / 2 : ℝ) (p.leafCount : ℝ) := by
  suffices h : ∀ N : ℕ, ∀ p₀ : Protocol X Y Z, p₀.leafCount ≤ N →
      ∃ p' : Protocol X Y Z, p'.run = p₀.run ∧
        (p'.depth : ℝ) ≤ 2 * Real.logb (3 / 2 : ℝ) (p₀.leafCount : ℝ) from
    h p.leafCount p le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p₀ hle
    by_cases h1 : p₀.leafCount ≤ 1
    · have hleaf : p₀.leafCount = 1 := by have := p₀.leafCount_pos; omega
      cases p₀ with
      | output out =>
        refine ⟨.output out, rfl, ?_⟩
        simp
      | alice _ lo hi =>
        have := lo.leafCount_pos; have := hi.leafCount_pos
        simp only [Protocol.leafCount_alice] at hleaf; omega
      | bob _ lo hi =>
        have := lo.leafCount_pos; have := hi.leafCount_pos
        simp only [Protocol.leafCount_bob] at hleaf; omega
    · have h2 : 2 ≤ p₀.leafCount := by omega
      obtain ⟨cX, cY, q, pOut, hev, hsum, hQl, hQu⟩ :=
        balanced_split_aux p₀.leafCount h2 p₀ (by omega)
      have hQ_pos : 0 < q.leafCount := q.leafCount_pos
      have hOut_pos : 0 < pOut.leafCount := pOut.leafCount_pos
      have hQ_lt : q.leafCount < p₀.leafCount := by omega
      have hOut_lt : pOut.leafCount < p₀.leafCount := by omega
      have hOut_qu : 3 * pOut.leafCount ≤ 2 * p₀.leafCount := by omega
      obtain ⟨q', hq'run, hq'd⟩ := ih q.leafCount (lt_of_lt_of_le hQ_lt hle) q le_rfl
      obtain ⟨r', hr'run, hr'd⟩ := ih pOut.leafCount (lt_of_lt_of_le hOut_lt hle) pOut le_rfl
      let p' : Protocol X Y Z := .alice cX r' (.bob cY r' q')
      refine ⟨p', ?_, ?_⟩
      · funext x y
        rw [hev x y]
        simp only [p', Protocol.run_alice, Protocol.run_bob, hq'run, hr'run]
        cases hcX : cX x <;> cases hcY : cY y <;> simp
      · have hlog_step : ∀ m : ℕ, 0 < m → 3 * m ≤ 2 * p₀.leafCount →
            2 * Real.logb (3 / 2 : ℝ) (m : ℝ) + 2 ≤
              2 * Real.logb (3 / 2 : ℝ) (p₀.leafCount : ℝ) := by
          intro m hmpos hmle
          have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
          have hL_r : (0 : ℝ) < (p₀.leafCount : ℝ) := by
            exact_mod_cast (by omega : 0 < p₀.leafCount)
          have hdiv_le : (m : ℝ) ≤ (p₀.leafCount : ℝ) / (3 / 2 : ℝ) := by
            have hle_r : 3 * (m : ℝ) ≤ 2 * (p₀.leafCount : ℝ) := by exact_mod_cast hmle
            linarith
          have hlog_le := Real.logb_le_logb_of_le (b := (3 / 2 : ℝ)) (by norm_num) hm_r hdiv_le
          rw [Real.logb_div hL_r.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog_le
          linarith
        have hd_le : p'.depth ≤ max r'.depth q'.depth + 2 := by
          simp only [p', Protocol.depth_alice, Protocol.depth_bob]
          omega
        have hd_r : (p'.depth : ℝ) ≤ max (r'.depth : ℝ) (q'.depth : ℝ) + 2 := by
          have : ((max r'.depth q'.depth + 2 : ℕ) : ℝ) =
              max (r'.depth : ℝ) (q'.depth : ℝ) + 2 := by
            push_cast; rfl
          exact (by exact_mod_cast hd_le : (p'.depth : ℝ) ≤ _).trans_eq this
        have hq_bound := hlog_step q.leafCount hQ_pos hQu
        have hr_bound := hlog_step pOut.leafCount hOut_pos hOut_qu
        have hmax_le : max (r'.depth : ℝ) (q'.depth : ℝ) ≤
            2 * Real.logb (3 / 2 : ℝ) (p₀.leafCount : ℝ) - 2 :=
          max_le (by linarith) (by linarith)
        linarith

/-- **Fact 12** (`arXiv:2503.24351`, Section 2; Rao–Yehudayoff Theorem 1.7):
given a protocol `p` with `ℓ` leaves, there exists a semantically equivalent protocol of depth at
most `⌈2 · log_{3/2}(ℓ)⌉`. -/
theorem fact_rebalancing {X Y Z : Type*} (p : Protocol X Y Z) :
    ∃ p' : Protocol X Y Z, p'.run = p.run ∧
      p'.depth ≤ Nat.ceil (2 * Real.logb (3 / 2 : ℝ) (p.leafCount : ℝ)) := by
  obtain ⟨p', hrun, hd⟩ := protocol_rebalance_depth_le p
  exact ⟨p', hrun, Nat.le_ceil _ |>.trans' hd |> Nat.cast_le.mp⟩

/-- Clean base-2 rebalancing corollary: any protocol computing `F` with at most `2 ^ K` leaves
implies `D(F) ≤ 4 * K`. -/
theorem ecomplexityFun_le_four_mul_of_leafCount_le_pow {X Y Z : Type*} [Finite X] [Finite Y]
    [Nonempty Z] {F : X → Y → Z} (p : Protocol X Y Z) (hp : p.run = F) (K : ℕ)
    (hK : p.leafCount ≤ 2 ^ K) :
    (Protocol.ecomplexityFun F).toNat ≤ 4 * K := by
  obtain ⟨p', hrun, hd⟩ := protocol_rebalance_depth_le p
  have hrunF : p'.run = F := hrun.trans hp
  have hle_cc : (Protocol.ecomplexityFun F).toNat ≤ p'.depth := by
    have h := Protocol.ecomplexityFun_le_depth hrunF
    rw [← ENat.natCast_toNat (ecomplexityFun_ne_top F)] at h
    exact Nat.cast_le.mp h
  have hp_pos : (0 : ℝ) < (p.leafCount : ℝ) := by exact_mod_cast p.leafCount_pos
  have hp_le : (p.leafCount : ℝ) ≤ ((3 / 2 : ℝ) ^ 2) ^ K := by
    have hK_r : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hK
    have h2_le : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    exact hK_r.trans (pow_le_pow_left₀ (by norm_num) h2_le K)
  have hlog_le : Real.logb (3 / 2 : ℝ) (p.leafCount : ℝ) ≤ 2 * (K : ℝ) := by
    have h := Real.logb_le_logb_of_le (b := (3 / 2 : ℝ)) (by norm_num) hp_pos hp_le
    rw [← pow_mul, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    simpa [Nat.cast_mul] using h
  have hd_le_4K : (p'.depth : ℝ) ≤ (4 * K : ℕ) := by
    push_cast
    linarith
  exact hle_cc.trans (by exact_mod_cast hd_le_4K)

end Papers.arxiv_2503_24351

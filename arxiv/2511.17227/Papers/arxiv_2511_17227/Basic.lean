module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for Hybrid Classical-Quantum Communication Lifting

Core definitions and elementary propositions from Section 2 (`contents/prelim.tex`) of
arXiv:2511.17227:
- Boolean function restrictions `f_{K, z}`, inner product, `ℓ¹` norm, Fourier degree,
  `ε`-approximate degree, and block sensitivity on arbitrary finite coordinate sets `J`;
- Entropic complexity measures (`def:entropic_measure`), their transitivity under multi-coordinate
  restrictions (`prop:entropic_transitivity`), and proofs that degree (`prop:deg_is_entropic`) and
  block sensitivity (`prop:bs_is_entropic`) are entropic;
- The inner product gadget `G(x, y) = ⟨x, y⟩ mod 2` and blockwise composition `G^J`;
- Finite probability distributions, marginals, conditionals, min-entropy `H_∞`, and `δ`-density
  (`def:blockwise_density`).
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset

/-! ### Inner product, norms, degree, approximate degree, and block sensitivity -/

/-- A real function on a Boolean cube is `±1`-valued (`f : {0, 1}^ι → {±1}`). -/
@[expose] def IsSignValued {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

theorem IsSignValued.abs_eq_one {ι : Type*} {f : (ι → Bool) → ℝ} (hf : IsSignValued f)
    (x : ι → Bool) : |f x| = 1 := by
  rcases hf x with h | h <;> simp [h]

theorem IsSignValued.sq_eq_one {ι : Type*} {f : (ι → Bool) → ℝ} (hf : IsSignValued f)
    (x : ι → Bool) : f x ^ 2 = 1 := by
  rcases hf x with h | h <;> norm_num [h]

/-- Convert a `{±1}`-valued real function back to a `Bool`-valued function (`1 ↦ false`,
`-1 ↦ true`) so `signVal ∘ toBoolFun = f`. -/
noncomputable def IsSignValued.toBoolFun {ι : Type*} (f : (ι → Bool) → ℝ) : (ι → Bool) → Bool :=
  fun x => decide (f x = -1)

theorem IsSignValued.signVal_toBoolFun {ι : Type*} {f : (ι → Bool) → ℝ} (hf : IsSignValued f)
    (x : ι → Bool) : signVal (IsSignValued.toBoolFun f x) = f x := by
  unfold IsSignValued.toBoolFun
  rcases hf x with h | h
  · simp [h]; norm_num
  · simp [h]

/-- Unnormalized inner product `⟨f, g⟩ = ∑_x f(x) g(x)` on a finite domain. -/
@[expose] def innerProd {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  ∑ x, f x * g x

theorem innerProd_eq_sum {α : Type*} [Fintype α] (f g : α → ℝ) :
    innerProd f g = ∑ x, f x * g x := rfl

theorem innerProd_comm {α : Type*} [Fintype α] (f g : α → ℝ) :
    innerProd f g = innerProd g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem innerProd_eq_card_mul_expect {α : Type*} [Fintype α] (f g : α → ℝ) :
    innerProd f g = (Fintype.card α : ℝ) * Finset.expect Finset.univ (fun x => f x * g x) := by
  rw [innerProd, Fintype.expect_eq_sum_div_card]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    simp
  · field_simp [Nat.cast_ne_zero.mpr hpos.ne']

/-- The `ℓ¹` norm `‖f‖₁ = ∑_x |f(x)|` on a finite domain. -/
@[expose] def l1Norm {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ x, |f x|

theorem l1Norm_eq_sum {α : Type*} [Fintype α] (f : α → ℝ) :
    l1Norm f = ∑ x, |f x| := rfl

theorem l1Norm_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_fourierCoeff_le_l1Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    |fourierCoeff f S| ≤ (2 : ℝ) ^ (-(Fintype.card ι : ℤ)) * l1Norm f := by
  rw [fourierCoeff_eq_sum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι),
    zpow_neg, zpow_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc |∑ x, f x * chi ℝ S x| ≤ ∑ x, |f x * chi ℝ S x| := abs_sum_le_sum_abs _ _
    _ = l1Norm f := by simp [l1Norm, abs_mul]

/-- Fourier / multilinear polynomial degree `deg(f)` of a real function on `{0, 1}^ι`. -/
noncomputable def realDegree {ι : Type*} (f : (ι → Bool) → ℝ) : ℕ :=
  BitString.totalDegree f

theorem realDegree_le_iff_fourierCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {d : ℕ} :
    realDegree f ≤ d ↔ ∀ S : Finset ι, d < S.card → fourierCoeff f S = 0 :=
  BitString.totalDegree_le_iff_fourierCoeff_eq_zero

theorem realDegree_le_card {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    realDegree f ≤ Fintype.card ι := by
  classical
  exact BitString.totalDegree_le_card f

/-- The `ε`-approximate degree `deg_ε(f)` of a real function `f : {0, 1}^ι → ℝ`: the smallest
degree of a real function `p` on `{0, 1}^ι` with `|f(x) - p(x)| ≤ ε` for all `x`. -/
noncomputable def realApproxDegree {ι : Type*} (ε : ℝ) (f : (ι → Bool) → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ ι d, ∀ x, |f x - p x| ≤ ε}

theorem realApproxDegree_le_of_mem_lowDegree {ι : Type*}
    {ε : ℝ} {f p : (ι → Bool) → ℝ} {d : ℕ}
    (hp : p ∈ lowDegree ℝ ι d) (h : ∀ x, |f x - p x| ≤ ε) :
    realApproxDegree ε f ≤ d :=
  Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_realApproxDegree {ι : Type*} [Finite ι]
    {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → ℝ) :
    ∃ p ∈ lowDegree ℝ ι (realApproxDegree ε f), ∀ x, |f x - p x| ≤ ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  exact Nat.sInf_mem (s := {d : ℕ | ∃ p ∈ lowDegree ℝ ι d, ∀ x, |f x - p x| ≤ ε})
    ⟨realDegree f, f, mem_lowDegree_totalDegree f, fun x => by simpa using hε⟩

theorem realApproxDegree_le_realDegree {ι : Type*} [Finite ι]
    {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → ℝ) :
    realApproxDegree ε f ≤ realDegree f := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  exact realApproxDegree_le_of_mem_lowDegree (mem_lowDegree_totalDegree f)
    (fun x => by simpa using hε)

theorem realApproxDegree_le_card {ι : Type*} [Fintype ι]
    {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → Bool) → ℝ) :
    realApproxDegree ε f ≤ Fintype.card ι :=
  (realApproxDegree_le_realDegree hε f).trans (realDegree_le_card f)

/-- Bridge between `realApproxDegree` of `signVal ∘ f` and `Cslib.QueryComplexity.approxDegree`. -/
theorem realApproxDegree_signVal_eq_cslib {n : ℕ} (ε : NNReal) (f : BooleanFunction n) :
    realApproxDegree (2 * (ε : ℝ)) (fun x => signVal (f x)) =
      QueryComplexity.approxDegree ε f := by
  have hset : {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, |signVal (f x) - p x| ≤ 2 * (ε : ℝ)} =
      {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, |p x - bitVal ℝ (f x)| ≤ (ε : ℝ)} := by
    ext d
    constructor
    · rintro ⟨p, hp, hpf⟩
      refine ⟨(2⁻¹ : ℝ) • (1 - p),
        Submodule.smul_mem _ _ (one_sub_mem_lowDegree hp), fun x => ?_⟩
      have hx := hpf x
      rw [signVal_eq_one_sub_two_mul_bitVal] at hx
      have hrewrite : ((2⁻¹ : ℝ) • (1 - p)) x - bitVal ℝ (f x) =
          (1 - 2 * bitVal ℝ (f x) - p x) / 2 := by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
        ring
      rw [hrewrite, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rintro ⟨p, hp, hpf⟩
      refine ⟨1 - (2 : ℝ) • p, one_sub_mem_lowDegree (Submodule.smul_mem _ _ hp), fun x => ?_⟩
      have hx := hpf x
      rw [signVal_eq_one_sub_two_mul_bitVal]
      have hrewrite : 1 - 2 * bitVal ℝ (f x) - (1 - (2 : ℝ) • p) x =
          2 * (p x - bitVal ℝ (f x)) := by
        simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrewrite, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  simpa [realApproxDegree, QueryComplexity.approxDegree] using congrArg sInf hset

/-- Flipping every coordinate in a block `B ⊆ ι` on `{0, 1}^ι`. -/
def flipBlockOn {ι : Type*} [DecidableEq ι] (B : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- A block `B` is sensitive for `f : {0, 1}^ι → ℝ` at `x` when `f(x) ≠ f(x^{⊕ B})`. -/
def IsRealSensitiveBlock {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (x : ι → Bool) (B : Finset ι) : Prop :=
  f (flipBlockOn B x) ≠ f x

/-- A family of pairwise disjoint sensitive blocks for `f` at `x`. -/
def IsRealSensitiveFamily {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ℝ)
    (x : ι → Bool) (F : Finset (Finset ι)) : Prop :=
  (∀ B ∈ F, IsRealSensitiveBlock f x B) ∧ (F : Set (Finset ι)).PairwiseDisjoint id

/-- Pointwise block sensitivity `bs(f, x)` for any real function `f : {0, 1}^ι → ℝ`. -/
noncomputable def realBlockSensitivityAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (IsRealSensitiveFamily f x)).sup Finset.card

/-- Block sensitivity `bs(f) = max_x bs(f, x)` for any real function `f : {0, 1}^ι → ℝ`. -/
noncomputable def realBlockSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℕ :=
  Finset.univ.sup (realBlockSensitivityAt f)

theorem card_le_realBlockSensitivityAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x : ι → Bool} {F : Finset (Finset ι)}
    (hF : IsRealSensitiveFamily f x F) : F.card ≤ realBlockSensitivityAt f x := by
  classical
  unfold realBlockSensitivityAt
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩)

theorem exists_isRealSensitiveFamily_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∃ F : Finset (Finset ι), IsRealSensitiveFamily f x F ∧ F.card = realBlockSensitivityAt f x := by
  classical
  have hne : (Finset.univ.filter (IsRealSensitiveFamily f x)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsRealSensitiveFamily]⟩⟩
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨F, (Finset.mem_filter.mp hF).2, hFcard.symm⟩

theorem exists_realBlockSensitivityAt_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    ∃ x : ι → Bool, realBlockSensitivityAt f x = realBlockSensitivity f := by
  have hne : (Finset.univ : Finset (ι → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup _ hne (realBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

/-- Bridge between `realBlockSensitivity` of `signVal ∘ f` and
`Cslib.QueryComplexity.blockSensitivity`. -/
theorem realBlockSensitivity_signVal_eq_cslib {n : ℕ} (f : BooleanFunction n) :
    realBlockSensitivity (fun x => signVal (f x)) = QueryComplexity.blockSensitivity f := by
  classical
  have hsens (x : BitString n) (B : Finset (Fin n)) :
      IsRealSensitiveBlock (fun y => signVal (f y)) x B ↔
        QueryComplexity.IsSensitiveBlock f x B := by
    have hflip : flipBlockOn B x = BitString.flipBlock B x := rfl
    change signVal (f (flipBlockOn B x)) ≠ signVal (f x) ↔ f (BitString.flipBlock B x) ≠ f x
    rw [hflip]
    constructor
    · intro h heq; exact h (congrArg signVal heq)
    · intro h heq
      apply h
      cases h1 : f (BitString.flipBlock B x) <;> cases h2 : f x <;>
        simp [h1, h2] at heq ⊢ <;> norm_num at heq
  have hfam (x : BitString n) (F : Finset (Finset (Fin n))) :
      IsRealSensitiveFamily (fun y => signVal (f y)) x F ↔
        QueryComplexity.IsSensitiveFamily f x F := by
    change ((∀ B ∈ F, IsRealSensitiveBlock (fun y => signVal (f y)) x B) ∧
        (F : Set (Finset (Fin n))).PairwiseDisjoint id) ↔
      ((∀ B ∈ F, QueryComplexity.IsSensitiveBlock f x B) ∧
        (F : Set (Finset (Fin n))).PairwiseDisjoint id)
    simp only [hsens]
  have hat (x : BitString n) :
      realBlockSensitivityAt (fun y => signVal (f y)) x =
        QueryComplexity.blockSensitivityAt f x := by
    change (Finset.univ.filter (IsRealSensitiveFamily (fun y => signVal (f y)) x)).sup
        Finset.card = (QueryComplexity.sensitiveFamilies f x).sup Finset.card
    congr 1
    ext F
    simp [hfam, QueryComplexity.mem_sensitiveFamilies]
  change Finset.univ.sup (realBlockSensitivityAt (fun y => signVal (f y))) =
    Finset.univ.sup (QueryComplexity.blockSensitivityAt f)
  exact Finset.sup_congr rfl fun x _ => hat x

/-- Reindexing coordinates by an equivalence preserves `realDegree`. -/
theorem realDegree_comp_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (e : κ ≃ ι) (f : (ι → Bool) → ℝ) :
    realDegree (fun x : κ → Bool => f (x ∘ e.symm)) = realDegree f := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨_⟩ := nonempty_fintype κ
  have hcoeff (S : Finset κ) :
      fourierCoeff (fun x : κ → Bool => f (x ∘ e.symm)) S =
        fourierCoeff f (S.map e.toEmbedding) := by
    rw [fourierCoeff, fourierCoeff]
    refine Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x => ?_
    have hcomp : x ∘ e.symm = Equiv.arrowCongr e (Equiv.refl Bool) x := rfl
    rw [hcomp]
    congr 1
    simp only [chi, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.arrowCongr]
  refine le_antisymm ?_ ?_
  · rw [realDegree_le_iff_fourierCoeff_eq_zero]
    intro S hS
    rw [hcoeff]
    exact (realDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl) (S.map e.toEmbedding)
      (by simpa using hS)
  · rw [realDegree_le_iff_fourierCoeff_eq_zero]
    intro T hT
    have hT' : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
      ext i; simp
    rw [← hT', ← hcoeff]
    exact (realDegree_le_iff_fourierCoeff_eq_zero.mp le_rfl) _ (by simpa using hT)

/-- Reindexing coordinates by an equivalence preserves `realApproxDegree`. -/
theorem realApproxDegree_comp_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (e : κ ≃ ι) (ε : ℝ) (f : (ι → Bool) → ℝ) :
    realApproxDegree ε (fun x : κ → Bool => f (x ∘ e.symm)) = realApproxDegree ε f := by
  classical
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨_⟩ := nonempty_fintype κ
  have hset : ∀ d : ℕ,
      (∃ p ∈ lowDegree ℝ κ d, ∀ x, |f (x ∘ e.symm) - p x| ≤ ε) ↔
      (∃ q ∈ lowDegree ℝ ι d, ∀ y, |f y - q y| ≤ ε) := by
    intro d
    constructor
    · rintro ⟨p, hp, hpe⟩
      refine ⟨fun y => p (y ∘ e), ?_, fun y => ?_⟩
      · rw [← BitString.totalDegree_le_iff_mem_lowDegree] at hp ⊢
        have heq : realDegree (fun y : ι → Bool => p (y ∘ e)) = realDegree p :=
          realDegree_comp_equiv e.symm p
        exact heq.trans_le hp
      · simpa [Function.comp_def] using hpe (y ∘ e)
    · rintro ⟨q, hq, hqe⟩
      refine ⟨fun x => q (x ∘ e.symm), ?_, fun x => hqe (x ∘ e.symm)⟩
      rw [← BitString.totalDegree_le_iff_mem_lowDegree] at hq ⊢
      have heq : realDegree (fun x : κ → Bool => q (x ∘ e.symm)) = realDegree q :=
        realDegree_comp_equiv e q
      exact heq.trans_le hq
  exact congrArg sInf (Set.ext hset)

private theorem realBlockSensitivity_comp_equiv_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (g : (β → Bool) → ℝ) :
    realBlockSensitivity (fun x : α → Bool => g (x ∘ e.symm)) ≤ realBlockSensitivity g := by
  obtain ⟨x, hx⟩ := exists_realBlockSensitivityAt_eq (fun x : α → Bool => g (x ∘ e.symm))
  obtain ⟨F, hF, hFcard⟩ := exists_isRealSensitiveFamily_card_eq
    (fun x : α → Bool => g (x ∘ e.symm)) x
  rw [← hx, ← hFcard]
  let mapB : Finset α ↪ Finset β := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hmapB (A : Finset α) : mapB A = A.map e.toEmbedding := rfl
  have hF' : IsRealSensitiveFamily g (x ∘ e.symm) (F.map mapB) := by
    constructor
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      have hsens := hF.1 A hA
      have hflip : flipBlockOn (mapB A) (x ∘ e.symm) = flipBlockOn A x ∘ e.symm := by
        funext j
        by_cases hj : e.symm j ∈ A
        · have hj' : j ∈ mapB A := by
            rw [hmapB]
            exact Finset.mem_map.mpr ⟨e.symm j, hj, e.apply_symm_apply j⟩
          simp [flipBlockOn, hj, hj']
        · have hj' : j ∉ mapB A := by
            rw [hmapB]
            intro hmem
            obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hmem
            exact hj (by simpa [← hae] using ha)
          simp [flipBlockOn, hj, hj']
      simpa [IsRealSensitiveBlock, hflip] using hsens
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_map.mp hB₁
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_map.mp hB₂
      have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
      change Disjoint (mapB A₁) (mapB A₂)
      rw [hmapB, hmapB]
      exact (Finset.disjoint_map e.toEmbedding).mpr (hF.2 hA₁ hA₂ hAne)
  calc F.card = (F.map mapB).card := (Finset.card_map _).symm
    _ ≤ realBlockSensitivityAt g (x ∘ e.symm) := card_le_realBlockSensitivityAt hF'
    _ ≤ realBlockSensitivity g := Finset.le_sup (Finset.mem_univ _)

/-- Reindexing coordinates by an equivalence preserves `realBlockSensitivity`. -/
theorem realBlockSensitivity_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (f : (ι → Bool) → ℝ) :
    realBlockSensitivity (fun x : κ → Bool => f (x ∘ e.symm)) = realBlockSensitivity f := by
  refine le_antisymm (realBlockSensitivity_comp_equiv_le e f) ?_
  have hback := realBlockSensitivity_comp_equiv_le e.symm (fun x : κ → Bool => f (x ∘ e.symm))
  have hfun : (fun y : ι → Bool => f ((y ∘ e.symm.symm) ∘ e.symm)) = f := by
    funext y; congr 1; funext i; simp
  simpa only [hfun] using hback

/-! ### Restrictions and entropic complexity measures (Section 2) -/

/-- Restrict `f : ({i // i ∈ J} → Bool) → ℝ` to coordinates `K ⊆ J` by fixing `J \ K` to `z`
(`f_{K, z}` in `contents/prelim.tex:11-12`). -/
@[expose] def restrictSub {ι : Type*} [DecidableEq ι] {J K : Finset ι}
    (f : (J → Bool) → ℝ) (z : ↥(J \ K) → Bool) (x : K → Bool) : ℝ :=
  f fun i =>
    if h : i.1 ∈ K then x ⟨i.1, h⟩
    else z ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩

/-- Restrict `f : (Fin n → Bool) → ℝ` to `K : Finset (Fin n)` by fixing `Kᶜ` to `z`. -/
@[expose] def restrictFromFull {n : ℕ} (f : (Fin n → Bool) → ℝ) (K : Finset (Fin n))
    (z : ↥(Kᶜ) → Bool) (x : K → Bool) : ℝ :=
  f fun i =>
    if h : i ∈ K then x ⟨i, h⟩
    else z ⟨i, Finset.mem_compl.mpr h⟩

/-- Restrict `f : (J → Bool) → ℝ` by fixing one coordinate `i ∈ J` to bit `b`. -/
@[expose] def restrictOne {ι : Type*} [DecidableEq ι] {J : Finset ι} (i : ι) (_hi : i ∈ J)
    (f : (J → Bool) → ℝ) (b : Bool) (x : ↥(J.erase i) → Bool) : ℝ :=
  f fun j =>
    if h : j.1 = i then b
    else x ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩

theorem restrictOne_apply {ι : Type*} [DecidableEq ι] {J : Finset ι} (i : ι) (hi : i ∈ J)
    (f : (J → Bool) → ℝ) (b : Bool) (x : ↥(J.erase i) → Bool) :
    restrictOne i hi f b x =
      f (fun j => if h : j.1 = i then b else x ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩) := rfl

theorem IsSignValued.restrictSub {ι : Type*} [DecidableEq ι] {J K : Finset ι}
    {f : (J → Bool) → ℝ} (hf : IsSignValued f) (z : ↥(J \ K) → Bool) :
    IsSignValued (Papers.arxiv_2511_17227.restrictSub (K := K) f z) :=
  fun _ => hf _

theorem IsSignValued.restrictFromFull {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsSignValued f)
    (K : Finset (Fin n)) (z : ↥(Kᶜ) → Bool) :
    IsSignValued (Papers.arxiv_2511_17227.restrictFromFull f K z) :=
  fun _ => hf _

/-- **Definition 2.2 (`def:entropic_measure`)**: A complexity measure `C` on real functions on
Boolean cubes `J → Bool` is *entropic* if fixing any single coordinate `i ∈ J` to some bit
`z_i ∈ {0, 1}` decreases `C` by at most `1`. -/
def IsEntropic (C : ∀ {ι : Type} [DecidableEq ι] (J : Finset ι), ((J → Bool) → ℝ) → ℕ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (J : Finset ι) (f : (J → Bool) → ℝ) (i : ι) (hi : i ∈ J),
    ∃ b : Bool, C J f ≤ C (J.erase i) (restrictOne i hi f b) + 1

/-- **Proposition 2.3 (`prop:entropic_transitivity`)**: If `C` is entropic, then for any coordinate
set `J`, any `f : {0, 1}^J → ℝ`, and any `K ⊆ J`, there exists `z ∈ {0, 1}^{J \ K}` such that
`C(f_{K, z}) ≥ C(f) - (|J| - |K|)` (written without `ℕ` subtraction as
`C(f) ≤ C(f_{K, z}) + (|J| - |K|)`). -/
theorem entropic_transitivity
    {C : ∀ {ι : Type} [DecidableEq ι] (J : Finset ι), ((J → Bool) → ℝ) → ℕ}
    (hC : IsEntropic C) {ι : Type} [DecidableEq ι]
    {J K : Finset ι} (hKJ : K ⊆ J) (f : (J → Bool) → ℝ) :
    ∃ z : ↥(J \ K) → Bool,
      C J f ≤ C K (restrictSub f z) + (J.card - K.card) := by
  have key : ∀ (m : ℕ) (J K : Finset ι) (_hKJ : K ⊆ J) (_hm : (J \ K).card = m)
      (f : (J → Bool) → ℝ),
      ∃ z : ↥(J \ K) → Bool, C J f ≤ C K (restrictSub f z) + m := by
    intro m
    induction m with
    | zero =>
      intro J K hKJ hm f
      have hJK : J = K := by
        have hsd : J \ K = ∅ := Finset.card_eq_zero.mp hm
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsd) hKJ
      subst hJK
      refine ⟨fun i => False.elim (by simpa using i.2), ?_⟩
      have hreq : restrictSub f (fun i => False.elim (by simpa using i.2)) = f := by
        funext x
        simp only [restrictSub]
        congr 1
        funext j
        simp [j.2]
      rw [hreq, add_zero]
    | succ m ih =>
      intro J K hKJ hm f
      have hne : (J \ K).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hiJ : i ∈ J := (Finset.mem_sdiff.mp hi).1
      have hiK : i ∉ K := (Finset.mem_sdiff.mp hi).2
      obtain ⟨b, hb⟩ := hC J f i hiJ
      have hKerase : K ⊆ J.erase i := Finset.subset_erase.mpr ⟨hKJ, hiK⟩
      have hsd : (J.erase i) \ K = (J \ K).erase i := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hm' : ((J.erase i) \ K).card = m := by
        rw [hsd, Finset.card_erase_of_mem hi, hm]
        omega
      obtain ⟨z', hz'⟩ := ih (J.erase i) K hKerase hm' (restrictOne i hiJ f b)
      let z : ↥(J \ K) → Bool := fun j =>
        if hji : j.1 = i then b
        else z' ⟨j.1, by rw [hsd]; exact Finset.mem_erase.mpr ⟨hji, j.2⟩⟩
      have hcomp : restrictSub f z = restrictSub (restrictOne i hiJ f b) z' := by
        funext x
        simp only [restrictSub, restrictOne]
        congr 1
        funext j
        by_cases hjK : j.1 ∈ K
        · have hji : j.1 ≠ i := fun h => hiK (h ▸ hjK)
          simp [hjK, hji]
        · by_cases hji : j.1 = i
          · simp [hji, hiK, z]
          · simp [hjK, hji, z]
      refine ⟨z, ?_⟩
      rw [hcomp]
      dsimp only at hb
      omega
  obtain ⟨z, hz⟩ := key (J \ K).card J K hKJ rfl f
  rw [Finset.card_sdiff_of_subset hKJ] at hz
  exact ⟨z, hz⟩

/-- Exact Fourier coefficient formula under fixing one coordinate `i ∈ J` to `b`. -/
theorem fourierCoeff_restrictOne {ι : Type*} [DecidableEq ι] {J : Finset ι}
    (i : ι) (hi : i ∈ J) (f : (J → Bool) → ℝ) (b : Bool) (S : Finset ↥(J.erase i)) :
    fourierCoeff (restrictOne i hi f b) S =
      fourierCoeff f (S.map ⟨fun j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩,
        fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) +
      (-1 : ℝ) ^ b.toNat *
        fourierCoeff f (insert ⟨i, hi⟩ (S.map ⟨fun j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩,
          fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩)) := by
  let emb : ↥(J.erase i) ↪ J :=
    ⟨fun j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩,
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let S₀ : Finset J := S.map emb
  have hiS₀ : (⟨i, hi⟩ : J) ∉ S₀ := by
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
    exact (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val hj)
  -- Split `J → Bool` into `Bool × (J.erase i → Bool)` via coordinate `⟨i, hi⟩`.
  have hemb (j : ↥(J.erase i)) : emb j = ⟨j.1, Finset.mem_of_mem_erase j.2⟩ := rfl
  let eqv : (J → Bool) ≃ Bool × (↥(J.erase i) → Bool) :=
    { toFun := fun x => (x ⟨i, hi⟩, fun j => x (emb j))
      invFun := fun p j => if h : j.1 = i then p.1 else p.2 ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩
      left_inv := fun x => by
        funext j
        by_cases h : j.1 = i
        · have hj : j = ⟨i, hi⟩ := Subtype.ext h
          subst hj; simp
        · simp [h, hemb]
      right_inv := fun p => by
        ext
        · simp
        · rename_i j
          have hj : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
          simp [hemb, hj] }
  have hchi₀ (c : Bool) (x : ↥(J.erase i) → Bool) :
      chi ℝ S₀ (eqv.symm (c, x)) = chi ℝ S x := by
    simp only [S₀, chi, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.1 ≠ i := (Finset.mem_erase.mp j.2).1
    simp [eqv, hemb, hj]
  have hchi₁ (c : Bool) (x : ↥(J.erase i) → Bool) :
      chi ℝ (insert ⟨i, hi⟩ S₀) (eqv.symm (c, x)) = (-1 : ℝ) ^ c.toNat * chi ℝ S x := by
    rw [chi, Finset.prod_insert hiS₀, ← chi, hchi₀]
    simp [eqv]
  have hcard : Fintype.card J = Fintype.card ↥(J.erase i) + 1 := by
    simp only [Fintype.card_coe]
    have := Finset.card_erase_add_one hi
    omega
  have hsum (T : Finset J) :
      fourierCoeff f T =
        (∑ x : ↥(J.erase i) → Bool,
          (f (eqv.symm (false, x)) * chi ℝ T (eqv.symm (false, x)) +
            f (eqv.symm (true, x)) * chi ℝ T (eqv.symm (true, x))) / 2) /
        (2 : ℝ) ^ Fintype.card ↥(J.erase i) := by
    rw [fourierCoeff_eq_sum, hcard, pow_succ', ← div_div, ← Finset.sum_div]
    congr 1; congr 1
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm,
      ← Finset.sum_add_distrib]
  rw [hsum S₀, hsum (insert ⟨i, hi⟩ S₀), mul_div_assoc', ← add_div, fourierCoeff_eq_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hchi₀, hchi₀, hchi₁, hchi₁]
  have hr : restrictOne i hi f b x = f (eqv.symm (b, x)) := rfl
  rw [hr]
  cases b <;> norm_num <;> ring

/-- **Proposition 2.4 (`prop:deg_is_entropic`)**: The Fourier degree `deg(·)` is entropic. -/
theorem deg_is_entropic :
    IsEntropic (fun J f => realDegree (ι := J) f) := by
  intro ι _ J f i hi
  dsimp only
  set d := realDegree f
  have hd_eq : totalDegree f = d := rfl
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · exact ⟨false, by omega⟩
  obtain ⟨I, hIcard, hIne⟩ := BitString.exists_card_eq_totalDegree_fourierCoeff_ne_zero hdpos.ne'
  let emb : ↥(J.erase i) ↪ J :=
    ⟨fun j => ⟨j.1, Finset.mem_of_mem_erase j.2⟩,
      fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let S : Finset ↥(J.erase i) :=
    (I.erase ⟨i, hi⟩).attach.map
      ⟨fun j => ⟨j.1.1, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp j.2).1 (Subtype.ext h), j.1.2⟩⟩,
        fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))⟩
  have hSmap : S.map emb = I.erase ⟨i, hi⟩ := by
    ext j
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and, emb]
    constructor
    · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
      exact hk
    · intro hj
      refine ⟨⟨j.1, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩⟩,
        ⟨⟨j, hj⟩, rfl⟩, Subtype.ext rfl⟩
  have hScard : S.card = (I.erase ⟨i, hi⟩).card := by
    rw [← Finset.card_map emb, hSmap]
  by_cases hiI : (⟨i, hi⟩ : J) ∈ I
  · have hcoeff (b : Bool) :
        fourierCoeff (restrictOne i hi f b) S =
          fourierCoeff f (I.erase ⟨i, hi⟩) + (-1 : ℝ) ^ b.toNat * fourierCoeff f I := by
      simpa only [emb, hSmap, Finset.insert_erase hiI] using fourierCoeff_restrictOne i hi f b S
    have hex : ∃ b : Bool, fourierCoeff (restrictOne i hi f b) S ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := hall false
      have h1 := hall true
      rw [hcoeff false] at h0
      rw [hcoeff true] at h1
      norm_num at h0 h1
      exact hIne (by linarith)
    obtain ⟨b, hb⟩ := hex
    refine ⟨b, ?_⟩
    have hle : S.card ≤ realDegree (restrictOne i hi f b) :=
      BitString.card_le_totalDegree_of_fourierCoeff_ne_zero hb
    have hcard_er : (I.erase ⟨i, hi⟩).card + 1 = d := by
      rw [Finset.card_erase_of_mem hiI, hIcard, hd_eq]
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨⟨i, hi⟩, hiI⟩
      omega
    omega
  · have hSmapI : S.map emb = I := by
      rw [hSmap, Finset.erase_eq_of_notMem hiI]
    have hcoeff (b : Bool) :
        fourierCoeff (restrictOne i hi f b) S =
          fourierCoeff f I + (-1 : ℝ) ^ b.toNat * fourierCoeff f (insert ⟨i, hi⟩ I) := by
      simpa only [emb, hSmapI] using fourierCoeff_restrictOne i hi f b S
    have hex : ∃ b : Bool, fourierCoeff (restrictOne i hi f b) S ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := hall false
      have h1 := hall true
      rw [hcoeff false] at h0
      rw [hcoeff true] at h1
      norm_num at h0 h1
      exact hIne (by linarith)
    obtain ⟨b, hb⟩ := hex
    refine ⟨b, ?_⟩
    have hle : S.card ≤ realDegree (restrictOne i hi f b) :=
      BitString.card_le_totalDegree_of_fourierCoeff_ne_zero hb
    have hScard' : S.card = d := by
      rw [hScard, Finset.erase_eq_of_notMem hiI, hIcard, hd_eq]
    omega

/-- **Proposition 2.5 (`prop:bs_is_entropic`)**: The block sensitivity `bs(·)` is entropic. -/
theorem bs_is_entropic :
    IsEntropic (fun J f => realBlockSensitivity (ι := J) f) := by
  intro ι _ J f i hi
  obtain ⟨x, hx⟩ := exists_realBlockSensitivityAt_eq f
  obtain ⟨F, hF, hFcard⟩ := exists_isRealSensitiveFamily_card_eq f x
  let b : Bool := x ⟨i, hi⟩
  let x' : ↥(J.erase i) → Bool := fun j => x ⟨j.1, Finset.mem_of_mem_erase j.2⟩
  let F₀ : Finset (Finset J) := F.filter fun B => (⟨i, hi⟩ : J) ∉ B
  have hcard_filter : F.card ≤ F₀.card + 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := F)
      (p := fun B : Finset J => (⟨i, hi⟩ : J) ∈ B)
    have hle1 : (F.filter fun B => (⟨i, hi⟩ : J) ∈ B).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ => ?_
      by_contra hne
      have hdisj := hF.2 (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hB₁).2
        (Finset.mem_filter.mp hB₂).2
    change F.card ≤ (F.filter fun B => (⟨i, hi⟩ : J) ∉ B).card + 1
    omega
  -- Map each block `B ∈ F₀` (which avoids `⟨i, hi⟩`) into `Finset ↥(J.erase i)`.
  let toEr (B : Finset J) : Finset ↥(J.erase i) :=
    Finset.univ.filter fun j => (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : J) ∈ B
  have hinj : Set.InjOn toEr (F₀ : Set (Finset J)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have h1 : (⟨i, hi⟩ : J) ∉ B₁ := (Finset.mem_filter.mp hB₁).2
    have h2 : (⟨i, hi⟩ : J) ∉ B₂ := (Finset.mem_filter.mp hB₂).2
    ext j
    by_cases hj : j.1 = i
    · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
      subst hj'; simp [h1, h2]
    · have hj' : j.1 ∈ J.erase i := Finset.mem_erase.mpr ⟨hj, j.2⟩
      have hmem := congrArg (fun s => (⟨j.1, hj'⟩ : ↥(J.erase i)) ∈ s) heq
      simpa [toEr] using hmem
  have hF' : IsRealSensitiveFamily (restrictOne i hi f b) x' (F₀.image toEr) := by
    constructor
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      have hiB : (⟨i, hi⟩ : J) ∉ B := (Finset.mem_filter.mp hB).2
      have hsens := hF.1 B hBF
      have hval1 : restrictOne i hi f b x' = f x := by
        simp only [restrictOne]
        congr 1; funext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hj'; simp [b]
        · simp [hj, x']
      have hval2 : restrictOne i hi f b (flipBlockOn (toEr B) x') = f (flipBlockOn B x) := by
        simp only [restrictOne]
        congr 1; funext j
        by_cases hj : j.1 = i
        · have hj' : j = ⟨i, hi⟩ := Subtype.ext hj
          subst hj'
          simp [flipBlockOn, hiB, b]
        · simp [hj, flipBlockOn, toEr, x']
      simpa only [IsRealSensitiveBlock, hval1, hval2] using hsens
    · intro B₁' hB₁' B₂' hB₂' hne
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hB₂'
      have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
      have hdisj := hF.2 (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hBne
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
  refine ⟨b, ?_⟩
  dsimp only
  have hle : (F₀.image toEr).card ≤ realBlockSensitivity (restrictOne i hi f b) :=
    (card_le_realBlockSensitivityAt hF').trans (Finset.le_sup (Finset.mem_univ _))
  rw [Finset.card_image_of_injOn hinj] at hle
  omega

/-! ### Inner product gadget and blockwise composition -/

/-- The inner product gadget `G : {0, 1}^b × {0, 1}^b → {0, 1}` over `𝔽₂`. -/
@[expose] def ipGadget {b : ℕ} (x y : BitString b) : Bool :=
  x ⬝ᵥ y

theorem ipGadget_apply {b : ℕ} (x y : BitString b) :
    ipGadget x y = ∑ k : Fin b, x k * y k := by
  unfold ipGadget dotProduct; rfl

theorem ipGadget_comm {b : ℕ} (x y : BitString b) : ipGadget x y = ipGadget y x :=
  dotProduct_comm x y

theorem ipGadget_add_left {b : ℕ} (x x' y : BitString b) :
    ipGadget (x + x') y = (ipGadget x y ^^ ipGadget x' y) := by
  change (x + x') ⬝ᵥ y = x ⬝ᵥ y + x' ⬝ᵥ y
  exact add_dotProduct x x' y

theorem ipGadget_zero_left {b : ℕ} (y : BitString b) : ipGadget (0 : BitString b) y = false := by
  change (0 : BitString b) ⬝ᵥ y = 0
  exact zero_dotProduct y

/-- Blockwise inner product gadget `G^J : Λ^J × Λ^J → {0, 1}^J`. -/
@[expose] def ipGadgetOn {ι : Type*} {b : ℕ} (J : Finset ι) (x y : J → BitString b) : J → Bool :=
  fun i => ipGadget (x i) (y i)

theorem ipGadgetOn_apply {ι : Type*} {b : ℕ} (J : Finset ι) (x y : J → BitString b) (i : J) :
    ipGadgetOn J x y i = ipGadget (x i) (y i) := rfl

/-- Full inner product gadget `G^n : Λ^n × Λ^n → {0, 1}^n`. -/
@[expose] def ipGadgetAll {n b : ℕ} (x y : Fin n → BitString b) : BitString n :=
  fun i => ipGadget (x i) (y i)

theorem ipGadgetAll_apply {n b : ℕ} (x y : Fin n → BitString b) (i : Fin n) :
    ipGadgetAll x y i = ipGadget (x i) (y i) := rfl

/-- Composed function `(f ∘ G^n)(x, y) = f(G^n(x, y))`. -/
@[expose] def composedFun {n b : ℕ} (f : (Fin n → Bool) → ℝ) (x y : Fin n → BitString b) : ℝ :=
  f (ipGadgetAll x y)

theorem composedFun_apply {n b : ℕ} (f : (Fin n → Bool) → ℝ) (x y : Fin n → BitString b) :
    composedFun f x y = f (ipGadgetAll x y) := rfl

theorem signVal_ipGadget_add_left {b : ℕ} (x x' y : BitString b) :
    signVal (ipGadget (x + x') y) = signVal (ipGadget x y) * signVal (ipGadget x' y) := by
  rw [ipGadget_add_left, signVal_xor]

private theorem signVal_finset_sum {α : Type*} (s : Finset α) (g : α → Bool) :
    signVal (∑ k ∈ s, g k) = ∏ k ∈ s, signVal (g k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hadd : g a + ∑ k ∈ s, g k = (g a ^^ ∑ k ∈ s, g k) := rfl
    rw [hadd, signVal_xor, ih]

/-- Sum of `(-1)^⟨x, y⟩` over `y ∈ {0, 1}^b` is `2^b` if `x = 0` and `0` otherwise. -/
theorem sum_signVal_ipGadget {b : ℕ} (x : BitString b) :
    ∑ y : BitString b, signVal (ipGadget x y) = if x = 0 then (2 : ℝ) ^ b else 0 := by
  have hchi (y : BitString b) :
      signVal (ipGadget x y) = chi ℝ (Finset.univ.filter fun k => x k = true) y := by
    rw [ipGadget_apply, signVal_finset_sum, chi_eq_prod_signVal,
      ← Finset.prod_filter_mul_prod_filter_not
        (s := Finset.univ) (p := fun k : Fin b => x k = true)]
    have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin b => x k = true), signVal (x k * y k) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin b => x k = true), signVal (y k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hxk : x k = true := (Finset.mem_filter.mp hk).2
      rw [hxk]; cases y k <;> rfl
    have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin b => ¬x k = true), signVal (x k * y k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hxk : x k = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2
      rw [hxk]; cases y k <;> rfl
    rw [h1, h2, mul_one]
  simp_rw [hchi]
  rw [BitString.sum_chi]
  have hiff : Finset.univ.filter (fun k : Fin b => x k = true) = ∅ ↔ x = 0 := by
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h; funext k
      have hk := h (Finset.mem_univ k)
      cases hx : x k <;> simp_all [Bool.zero_eq_false]
    · rintro rfl k _; simp [Bool.zero_eq_false]
  simp only [hiff, Fintype.card_fin]

/-! ### Finite probability distributions, marginals, min-entropy, and `δ`-density -/

/-- A probability distribution on a finite type `α`. -/
@[ext] structure FinDist (α : Type*) [Fintype α] where
  /-- Point mass `𝒟(x) = Pr[X = x]`. -/
  prob : α → ℝ
  /-- Every probability mass is nonnegative. -/
  prob_nonneg : ∀ x, 0 ≤ prob x
  /-- Probabilities sum to `1`. -/
  sum_prob : ∑ x, prob x = 1

namespace FinDist

/-- Every probability mass is at most `1`. -/
theorem prob_le_one {α : Type*} [Fintype α] (μ : FinDist α) (x : α) : μ.prob x ≤ 1 := by
  have h := Finset.single_le_sum (fun y _ => μ.prob_nonneg y) (Finset.mem_univ x)
  linarith [μ.sum_prob]

/-- Uniform distribution on a nonempty finite set `U ⊆ α`. -/
noncomputable def uniformOfFinset {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (hU : U.Nonempty) : FinDist α where
  prob x := if x ∈ U then (U.card : ℝ)⁻¹ else 0
  prob_nonneg x := by split_ifs <;> positivity
  sum_prob := by
    have hcard : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hU).ne'
    simp [Finset.sum_ite_mem, hcard]

theorem uniformOfFinset_prob {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (hU : U.Nonempty) (x : α) :
    (uniformOfFinset U hU).prob x = if x ∈ U then (U.card : ℝ)⁻¹ else 0 := by
  unfold uniformOfFinset; rfl

/-- Pushforward distribution `𝒟_{f(X)}` of `μ` along `f : α → β`. -/
noncomputable def map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) : FinDist β where
  prob y := ∑ x with f x = y, μ.prob x
  prob_nonneg y := Finset.sum_nonneg fun _ _ => μ.prob_nonneg _
  sum_prob := by
    rw [Finset.sum_fiberwise]
    exact μ.sum_prob

theorem map_prob {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) (y : β) :
    (μ.map f).prob y = ∑ x with f x = y, μ.prob x := by
  unfold map; rfl

theorem sum_map_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) (g : β → ℝ) :
    ∑ y, (μ.map f).prob y * g y = ∑ x, μ.prob x * g (f x) := by
  simp only [map_prob, Finset.sum_mul]
  calc ∑ y : β, ∑ x with f x = y, μ.prob x * g y
      = ∑ y : β, ∑ x with f x = y, μ.prob x * g (f x) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x : α, μ.prob x * g (f x) := Finset.sum_fiberwise _ _ _

/-- Product distribution `μ ⊗ ν` of independent random variables. -/
def prod {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  prob_nonneg p := mul_nonneg (μ.prob_nonneg p.1) (ν.prob_nonneg p.2)
  sum_prob := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ν.sum_prob, mul_one, μ.sum_prob]

theorem prod_prob {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (a : α) (b : β) :
    (μ.prod ν).prob (a, b) = μ.prob a * ν.prob b := by
  unfold prod; rfl

/-- Restriction of a vector `x : J → Λ` to a subset `I ⊆ J`. -/
@[expose] def restrictVec {ι : Type*} {Λ : Type*} {J I : Finset ι} (hIJ : I ⊆ J)
    (x : J → Λ) : I → Λ :=
  fun i => x ⟨i.1, hIJ i.2⟩

theorem restrictVec_apply {ι : Type*} {Λ : Type*} {J I : Finset ι} (hIJ : I ⊆ J)
    (x : J → Λ) (i : I) : restrictVec hIJ x i = x ⟨i.1, hIJ i.2⟩ := rfl

/-- Marginal distribution `𝒟_{X_I}` on a subset of coordinates `I ⊆ J`. -/
@[expose] noncomputable def marginal {ι : Type*} [DecidableEq ι] {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] {J I : Finset ι} (hIJ : I ⊆ J) (μ : FinDist (J → Λ)) : FinDist (I → Λ) :=
  μ.map (restrictVec hIJ)

theorem marginal_prob {ι : Type*} [DecidableEq ι] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {J I : Finset ι} (hIJ : I ⊆ J) (μ : FinDist (J → Λ)) (a : I → Λ) :
    (μ.marginal hIJ).prob a = ∑ x with restrictVec hIJ x = a, μ.prob x := by
  unfold marginal map; rfl

theorem sum_marginal_mul {ι : Type*} [DecidableEq ι] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {J I : Finset ι} (hIJ : I ⊆ J) (μ : FinDist (J → Λ)) (g : (I → Λ) → ℝ) :
    ∑ a, (μ.marginal hIJ).prob a * g a = ∑ x, μ.prob x * g (restrictVec hIJ x) :=
  sum_map_mul μ (restrictVec hIJ) g

theorem marginal_marginal {ι : Type*} [DecidableEq ι] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {J K I : Finset ι} (hIK : I ⊆ K) (hKJ : K ⊆ J) (μ : FinDist (J → Λ)) :
    (μ.marginal hKJ).marginal hIK = μ.marginal (hIK.trans hKJ) := by
  ext a
  simp only [FinDist.marginal, FinDist.map_prob]
  rw [← Finset.sum_fiberwise_of_maps_to (g := restrictVec hKJ)
    (t := Finset.univ.filter (fun z : K → Λ => restrictVec hIK z = a))]
  · refine Finset.sum_congr rfl fun z hz => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨fun hy => ⟨by rw [← hz, ← hy]; rfl, hy⟩, fun h => h.2⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy

/-- Conditional distribution `𝒟_{X | f(X) = y}` when `Pr[f(X) = y] > 0`. -/
@[expose] noncomputable def cond {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) (y : β) (hy : 0 < (μ.map f).prob y) : FinDist α where
  prob x := if f x = y then μ.prob x / (μ.map f).prob y else 0
  prob_nonneg x := by
    split_ifs
    · exact div_nonneg (μ.prob_nonneg x) hy.le
    · exact le_rfl
  sum_prob := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hy.ne'

theorem cond_prob {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) (y : β) (hy : 0 < (μ.map f).prob y) (x : α) :
    (μ.cond f y hy).prob x = if f x = y then μ.prob x / (μ.map f).prob y else 0 := rfl

/-- Maximum point mass `max_x 𝒟(x)` of a distribution on a nonempty finite type. -/
noncomputable def maxProb {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty μ.prob

theorem prob_le_maxProb {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) (x : α) :
    μ.prob x ≤ μ.maxProb :=
  Finset.le_sup' μ.prob (Finset.mem_univ x)

theorem maxProb_pos {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) :
    0 < μ.maxProb := by
  by_contra hle
  push Not at hle
  have h0 : ∀ x : α, μ.prob x = 0 := fun x =>
    le_antisymm ((μ.prob_le_maxProb x).trans hle) (μ.prob_nonneg x)
  have hs := μ.sum_prob
  simp [h0] at hs

theorem exists_prob_eq_maxProb {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) :
    ∃ x : α, μ.prob x = μ.maxProb := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ.prob
  exact ⟨x, hx.symm⟩

/-- Min-entropy `H_∞(X) = log₂(1 / max_x 𝒟_X(x))` (`contents/prelim.tex:217`). -/
noncomputable def minEntropy {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) : ℝ :=
  Real.logb 2 (1 / μ.maxProb)

theorem minEntropy_nonneg {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) :
    0 ≤ μ.minEntropy := by
  unfold minEntropy
  apply Real.logb_nonneg (by norm_num)
  rw [one_le_div μ.maxProb_pos]
  obtain ⟨x, hx⟩ := μ.exists_prob_eq_maxProb
  rw [← hx]
  exact μ.prob_le_one x

/-- Equivalent characterization `H_∞(X) ≥ t ↔ ∀ x, 𝒟_X(x) ≤ 2^(-t)`. -/
theorem le_minEntropy_iff {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) (t : ℝ) :
    t ≤ μ.minEntropy ↔ ∀ x, μ.prob x ≤ (2 : ℝ) ^ (-t) := by
  have hmp : 0 < μ.maxProb := μ.maxProb_pos
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hiff : t ≤ μ.minEntropy ↔ μ.maxProb ≤ (2 : ℝ) ^ (-t) := by
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
    rw [minEntropy, Real.le_logb_iff_rpow_le h2 (div_pos one_pos hmp),
      le_div_iff₀ hmp, ← le_div_iff₀' h2t, one_div,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hiff]
  constructor
  · intro h x; exact (μ.prob_le_maxProb x).trans h
  · intro h
    obtain ⟨x, hx⟩ := μ.exists_prob_eq_maxProb
    exact hx ▸ h x

theorem minEntropy_le_logb_card {α : Type*} [Fintype α] [Nonempty α] (μ : FinDist α) :
    μ.minEntropy ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (1 : ℝ) ≤ (Fintype.card α : ℝ) * μ.maxProb := by
    calc (1 : ℝ) = ∑ x : α, μ.prob x := μ.sum_prob.symm
      _ ≤ ∑ _x : α, μ.maxProb := Finset.sum_le_sum fun x _ => μ.prob_le_maxProb x
      _ = (Fintype.card α : ℝ) * μ.maxProb := by simp
  rw [minEntropy]
  refine Real.logb_le_logb_of_le (by norm_num) (div_pos one_pos μ.maxProb_pos) ?_
  rw [div_le_iff₀ μ.maxProb_pos]
  linarith

/-- Sum of squared probabilities bounded by `2^(-H_∞(X))`. -/
theorem sum_prob_sq_le {α : Type*} [Fintype α] (μ : FinDist α) {M : ℝ}
    (hM : ∀ x, μ.prob x ≤ M) : ∑ x, μ.prob x ^ 2 ≤ M := by
  calc ∑ x, μ.prob x ^ 2
      ≤ ∑ x, M * μ.prob x := Finset.sum_le_sum fun x _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hM x) (μ.prob_nonneg x)
    _ = M * ∑ x, μ.prob x := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [μ.sum_prob, mul_one]

/-- Probability mass `Pr_{X ~ μ}[P X]` of an event `P : α → Prop`. -/
noncomputable def probEvent {α : Type*} [Fintype α] (μ : FinDist α) (P : α → Prop) : ℝ := by
  classical
  exact ∑ x with P x, μ.prob x

theorem probEvent_eq_sum {α : Type*} [Fintype α] (μ : FinDist α) (P : α → Prop)
    [DecidablePred P] :
    μ.probEvent P = ∑ x with P x, μ.prob x := by
  classical
  unfold probEvent
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp

/-- **Definition 2.8 (`def:blockwise_density`)**: A distribution on `Λ^J` (where `Λ = {0, 1}^b`) is
`δ`-dense if `H_∞(X_I) ≥ δ · b · |I|` (equivalently `𝒟_{X_I}(x) ≤ 2^(-δ b |I|)`) for every
`I ⊆ J`. -/
@[expose] def IsDense {ι : Type*} [DecidableEq ι] {b : ℕ} {J : Finset ι}
    (δ : ℝ) (μ : FinDist (J → BitString b)) : Prop :=
  ∀ (I : Finset ι) (hIJ : I ⊆ J) (x : I → BitString b),
    (μ.marginal hIJ).prob x ≤ (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ)))

theorem isDense_iff {ι : Type*} [DecidableEq ι] {b : ℕ} {J : Finset ι}
    (δ : ℝ) (μ : FinDist (J → BitString b)) :
    μ.IsDense δ ↔ ∀ (I : Finset ι) (hIJ : I ⊆ J) (x : I → BitString b),
      (μ.marginal hIJ).prob x ≤ (2 : ℝ) ^ (-(δ * (b : ℝ) * (I.card : ℝ))) := Iff.rfl

theorem isDense_iff_minEntropy {ι : Type*} [DecidableEq ι] {b : ℕ} {J : Finset ι}
    (δ : ℝ) (μ : FinDist (J → BitString b)) :
    μ.IsDense δ ↔ ∀ (I : Finset ι) (hIJ : I ⊆ J),
      δ * (b : ℝ) * (I.card : ℝ) ≤ (μ.marginal hIJ).minEntropy := by
  constructor
  · intro h I hIJ
    exact (le_minEntropy_iff _ _).mpr (h I hIJ)
  · intro h I hIJ x
    exact (le_minEntropy_iff _ _).mp (h I hIJ) x

theorem IsDense.mono_delta {ι : Type*} [DecidableEq ι] {b : ℕ} {J : Finset ι}
    {δ₁ δ₂ : ℝ} {μ : FinDist (J → BitString b)} (hμ : μ.IsDense δ₂) (hδ : δ₁ ≤ δ₂) :
    μ.IsDense δ₁ := by
  intro I hIJ x
  refine (hμ I hIJ x).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hb : (0 : ℝ) ≤ (b : ℝ) * (I.card : ℝ) := by positivity
  nlinarith

theorem IsDense.marginal {ι : Type*} [DecidableEq ι] {b : ℕ} {J K : Finset ι}
    (hKJ : K ⊆ J) {δ : ℝ} {μ : FinDist (J → BitString b)} (hμ : μ.IsDense δ) :
    (μ.marginal hKJ).IsDense δ := by
  intro I hIK x
  have hIJ : I ⊆ J := hIK.trans hKJ
  have hmarg : (μ.marginal hKJ).marginal hIK = μ.marginal hIJ := by
    ext a
    simp only [FinDist.marginal, FinDist.map_prob]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : J → BitString b => restrictVec hKJ y)
      (t := Finset.univ.filter (fun z : K → BitString b => restrictVec hIK z = a))]
    · refine Finset.sum_congr rfl fun z hz => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      constructor
      · intro hy; exact ⟨by rw [← hz, ← hy]; rfl, hy⟩
      · exact fun h => h.2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
  rw [hmarg]
  exact hμ I hIJ x

/-- The uniform distribution on all of `Λ^J` is `1`-dense. -/
theorem uniformOfFinset_univ_isDense {ι : Type*} [DecidableEq ι] {b : ℕ} (J : Finset ι) :
    (uniformOfFinset (Finset.univ : Finset (J → BitString b)) Finset.univ_nonempty).IsDense 1 := by
  intro I hIJ a
  rw [marginal_prob]
  have hcard_univ : (Finset.univ : Finset (J → BitString b)).card = 2 ^ (b * J.card) := by
    simp [Fintype.card_bool, Fintype.card_fin, pow_mul]
  have hfiber : (Finset.univ.filter fun x : J → BitString b => restrictVec hIJ x = a).card =
      2 ^ (b * (J \ I).card) := by
    let eqv : {x : J → BitString b // restrictVec hIJ x = a} ≃ (↥(J \ I) → BitString b) :=
      { toFun := fun x j => x.1 ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
        invFun := fun y =>
          ⟨fun j => if h : j.1 ∈ I then a ⟨j.1, h⟩
            else y ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩,
           by funext i; simp [restrictVec, i.2]⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; funext j
          by_cases h : j.1 ∈ I
          · simp only [h, ↓reduceDIte]
            exact (congrFun hx ⟨j.1, h⟩).symm
          · simp [h]
        right_inv := fun y => by
          funext j
          have hj : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
          simp [hj] }
    rw [← Fintype.card_subtype, Fintype.card_congr eqv]
    simp [Fintype.card_bool, Fintype.card_fin, pow_mul]
  simp only [uniformOfFinset_prob, Finset.mem_univ, ↓reduceIte, Finset.sum_const, nsmul_eq_mul,
    hfiber, hcard_univ]
  have hadd : b * (J \ I).card + b * I.card = b * J.card := by
    rw [← mul_add, Finset.card_sdiff_add_card_eq_card hIJ]
  have h2pow : ((2 : ℝ) ^ (b * (J \ I).card)) * ((2 : ℝ) ^ (b * J.card))⁻¹ =
      (2 : ℝ) ^ (-(1 * (b : ℝ) * (I.card : ℝ))) := by
    rw [one_mul, ← Nat.cast_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, ← hadd, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (b * (J \ I).card) ≠ 0), one_mul]
  exact_mod_cast h2pow.le

end FinDist

end Papers.arxiv_2511_17227

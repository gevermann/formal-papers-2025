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
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_24351.Defs
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_24351.MatrixHelpers

/-!
# Entropy Subadditivity and the Dense Monochromatic Rectangle Lemma (`arXiv:2503.24351`, Section 3)

This module proves the core information-theoretic machinery of Section 3 of Siddharth Iyer,
*Lifting for Arbitrary Gadgets* (`arXiv:2503.24351`), over an arbitrary field `R`:
- `sum_conditionalEntropy_maskLt_prefix`, `sum_conditionalEntropy_maskGt_prefix`: prefix and suffix
  conditional entropy chain rules on `Cslib.Probability.PMF`.
- `claim_subadditivity`: Claim `claim:subadditivity` lower-bounding the coordinatewise conditional
  entropy sum on a heavy rectangle under the conditioned product distribution.
- `dense_monochromatic_rectangle_mul` and `dense_monochromatic_rectangle` (`lem:dense-rectangle`):
  if `f ∘ g` is covered by at most `2 ^ T` monochromatic rectangles, then `g` contains a nonempty
  monochromatic rectangle of density at least `2 ^ (-2T / s(f)) · (4 · rk_R(g)) ^ (-2)`.
-/

public section

namespace Papers.arxiv_2503_24351

open Cslib Cslib.Communication Cslib.Probability

/-! ## 1. Coordinate Masks, PMF Chain Rules, and Claim `claim:subadditivity` -/

/-- Mask coordinates strictly below `k` on `Fin n → α`. -/
@[expose] def maskLt {n : ℕ} {α : Type*} (k : ℕ) (u : Fin n → α) : Fin n → Option α :=
  fun i ↦ if i.val < k then some (u i) else none

/-- Mask coordinates `≥ k` on `Fin n → α`. -/
@[expose] def maskGe {n : ℕ} {α : Type*} (k : ℕ) (v : Fin n → α) : Fin n → Option α :=
  fun i ↦ if k ≤ i.val then some (v i) else none

/-- Mask coordinates strictly above `k` (`k < i`, equal to `maskGe (k + 1)`). -/
@[expose] def maskGt {n : ℕ} {α : Type*} (k : ℕ) (v : Fin n → α) : Fin n → Option α :=
  fun i ↦ if k < i.val then some (v i) else none

/-- Construct a `PMF` on a finite type from a nonnegative real mass function summing to `1`. -/
private noncomputable def pmfOfReal {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1) : PMF Ω :=
  ⟨fun ω ↦ ENNReal.ofReal (w ω), by
    have h1 : (∑ ω : Ω, ENNReal.ofReal (w ω)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnn ω), hsum, ENNReal.ofReal_one]
    rw [← h1]
    exact hasSum_fintype _⟩

private theorem pmfOfReal_toReal {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hnn : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1) (ω : Ω) :
    (pmfOfReal w hnn hsum ω).toReal = w ω :=
  ENNReal.toReal_ofReal (hnn ω)

/-- Prefix chain rule for the first `s ≤ n` coordinates of `u : Fin n → X` given side information
`z : Z` together with the suffix `maskGe s u`. -/
theorem sum_conditionalEntropy_maskLt_prefix {n s : ℕ} (hsn : s ≤ n) {X Z : Type*}
    [Finite X] [Finite Z] (p : PMF ((Fin n → X) × Z)) :
    (∑ k : Fin s,
      PMF.conditionalEntropy
        (p.map fun x ↦ ((maskLt k.val x.1, maskGe s x.1, x.2),
          x.1 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩))) =
      PMF.conditionalEntropy (p.map fun x ↦ ((maskGe s x.1, x.2), x.1)) := by
  classical
  let M : ℕ → PMF ((Fin n → Option X) × (Fin n → Option X) × Z) := fun m ↦
    p.map fun x ↦ (maskLt m x.1, maskGe s x.1, x.2)
  have hM0 : PMF.entropy (M 0) = PMF.entropy (p.map fun x ↦ (maskGe s x.1, x.2)) := by
    let ι : (Fin n → Option X) × Z → (Fin n → Option X) × (Fin n → Option X) × Z :=
      fun t ↦ (fun _ ↦ none, t.1, t.2)
    have hM0_eq : M 0 = (p.map fun x ↦ (maskGe s x.1, x.2)).map ι := by
      rw [PMF.map_comp]
      refine congrArg (fun f ↦ p.map f) ?_
      funext ⟨u, z⟩
      refine Prod.ext ?_ rfl
      funext i
      simp [maskLt, ι]
    rw [hM0_eq]
    exact PMF.entropy_map_of_injective _ fun _ _ h ↦ Prod.ext (congrArg (fun t ↦ t.2.1) h)
      (congrArg (fun t ↦ t.2.2) h)
  have hMs : PMF.entropy (M s) = PMF.entropy (p.map fun x ↦ ((maskGe s x.1, x.2), x.1)) := by
    let f₁ : (Fin n → X) × Z → (Fin n → Option X) × (Fin n → Option X) × Z :=
      fun x ↦ (maskLt s x.1, maskGe s x.1, x.2)
    let f₂ : (Fin n → X) × Z → ((Fin n → Option X) × Z) × (Fin n → X) :=
      fun x ↦ ((maskGe s x.1, x.2), x.1)
    have hf₁ : Function.Injective f₁ := by
      rintro ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h
      have hz : z₁ = z₂ := congrArg (fun t ↦ t.2.2) h
      have hu : u₁ = u₂ := by
        funext i
        by_cases hi : i.val < s
        · have h1 := congrFun (congrArg Prod.fst h) i
          simp only [f₁, maskLt, hi, ↓reduceIte, Option.some.injEq] at h1
          exact h1
        · have h2 := congrFun (congrArg (fun t ↦ t.2.1) h) i
          have hge : s ≤ i.val := not_lt.mp hi
          simp only [f₁, maskGe, hge, ↓reduceIte, Option.some.injEq] at h2
          exact h2
      exact Prod.ext hu hz
    have hf₂ : Function.Injective f₂ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (congrArg Prod.snd h) (congrArg (fun t ↦ t.1.2) h)
    calc
      PMF.entropy (M s) = PMF.entropy p := PMF.entropy_map_of_injective p hf₁
      _ = PMF.entropy (p.map f₂) := (PMF.entropy_map_of_injective p hf₂).symm
  have hstep : ∀ k : Fin s,
      PMF.conditionalEntropy
        (p.map fun x ↦ ((maskLt k.val x.1, maskGe s x.1, x.2),
          x.1 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩)) =
        PMF.entropy (M (k.val + 1)) - PMF.entropy (M k.val) := by
    intro k
    let kn : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩
    let pK := p.map fun x ↦ ((maskLt k.val x.1, maskGe s x.1, x.2), x.1 kn)
    have hfst : pK.map Prod.fst = M k.val := by
      dsimp [pK, M]
      rw [PMF.map_comp]
      rfl
    let stepFn : ((Fin n → Option X) × (Fin n → Option X) × Z) × X →
        (Fin n → Option X) × (Fin n → Option X) × Z :=
      fun t ↦ (Function.update t.1.1 kn (some t.2), t.1.2.1, t.1.2.2)
    have hcomp : ∀ u : Fin n → X,
        Function.update (maskLt k.val u) kn (some (u kn)) = maskLt (k.val + 1) u := by
      intro u
      funext i
      by_cases hki : i = kn
      · subst hki; simp [Function.update, maskLt, kn]
      · have hne : i.val ≠ k.val := fun h ↦ hki (Fin.ext h)
        have hlt_iff : i.val < k.val + 1 ↔ i.val < k.val := by omega
        simp [Function.update, hki, maskLt, hlt_iff]
    have hpush : M (k.val + 1) = pK.map stepFn := by
      dsimp [M, pK]
      rw [PMF.map_comp]
      refine congrArg (fun f ↦ p.map f) ?_
      funext ⟨u, z⟩
      exact Prod.ext (hcomp u).symm rfl
    have hinj : Set.InjOn stepFn pK.support := by
      rintro ⟨⟨uOpt₁, sOpt₁, z₁⟩, x₁⟩ h₁ ⟨⟨uOpt₂, sOpt₂, z₂⟩, x₂⟩ h₂ heq
      obtain ⟨⟨u₁, _⟩, _, h1eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
      obtain ⟨⟨u₂, _⟩, _, h2eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
      have h1none : uOpt₁ kn = none := by
        have hu : maskLt k.val u₁ = uOpt₁ := congrArg (fun t ↦ t.1.1) h1eq
        rw [← hu]; simp [maskLt, kn]
      have h2none : uOpt₂ kn = none := by
        have hu : maskLt k.val u₂ = uOpt₂ := congrArg (fun t ↦ t.1.1) h2eq
        rw [← hu]; simp [maskLt, kn]
      have hupd : Function.update uOpt₁ kn (some x₁) = Function.update uOpt₂ kn (some x₂) :=
        congrArg Prod.fst heq
      have hx : x₁ = x₂ := by
        have hk := congrFun hupd kn
        simpa [Function.update] using hk
      have hu : uOpt₁ = uOpt₂ := by
        funext i
        by_cases hki : i = kn
        · subst hki; rw [h1none, h2none]
        · have hi := congrFun hupd i
          simpa [Function.update, hki] using hi
      have hsOpt : sOpt₁ = sOpt₂ := congrArg (fun t ↦ t.2.1) heq
      have hz : z₁ = z₂ := congrArg (fun t ↦ t.2.2) heq
      simp only [Prod.mk.injEq]
      exact ⟨⟨hu, hsOpt, hz⟩, hx⟩
    have hH : PMF.entropy (M (k.val + 1)) = PMF.entropy pK := by
      rw [hpush]
      exact PMF.entropy_map_of_injOn pK hinj
    rw [PMF.conditionalEntropy, hfst, ← hH]
  simp_rw [hstep]
  have hteles : ∀ m : ℕ, m ≤ s →
      (∑ i ∈ Finset.range m, (PMF.entropy (M (i + 1)) - PMF.entropy (M i))) =
        PMF.entropy (M m) - PMF.entropy (M 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      ring
  have hfin : (∑ k : Fin s, (PMF.entropy (M (k.val + 1)) - PMF.entropy (M k.val))) =
      ∑ i ∈ Finset.range s, (PMF.entropy (M (i + 1)) - PMF.entropy (M i)) :=
    Fin.sum_univ_eq_sum_range (fun i ↦ PMF.entropy (M (i + 1)) - PMF.entropy (M i)) s
  rw [hfin, hteles s le_rfl, hMs, hM0, PMF.conditionalEntropy]
  have hfst_eq : ((p.map fun x ↦ ((maskGe s x.1, x.2), x.1)).map Prod.fst) =
      (p.map fun x ↦ (maskGe s x.1, x.2)) := by
    rw [PMF.map_comp]; rfl
  rw [hfst_eq]

/-- Suffix chain rule for the first `s ≤ n` coordinates of `v : Fin n → Y` given side information
`z : Z` together with `maskGt k.val v`. -/
theorem sum_conditionalEntropy_maskGt_prefix {n s : ℕ} (hsn : s ≤ n) {Y Z : Type*}
    [Finite Y] [Finite Z] (p : PMF ((Fin n → Y) × Z)) :
    (∑ k : Fin s,
      PMF.conditionalEntropy
        (p.map fun x ↦ ((maskGt k.val x.1, x.2),
          x.1 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩))) =
      PMF.conditionalEntropy (p.map fun x ↦ ((maskGe s x.1, x.2), x.1)) := by
  classical
  let M : ℕ → PMF ((Fin n → Option Y) × Z) := fun m ↦ p.map fun x ↦ (maskGe m x.1, x.2)
  have hM0 : PMF.entropy (M 0) = PMF.entropy (p.map fun x ↦ ((maskGe s x.1, x.2), x.1)) := by
    have hf₁ : Function.Injective (fun x : (Fin n → Y) × Z ↦ (maskGe 0 x.1, x.2)) := by
      rintro ⟨v₁, z₁⟩ ⟨v₂, z₂⟩ h
      dsimp only at h
      have hv : v₁ = v₂ := by
        funext i
        have hi := congrFun (congrArg Prod.fst h) i
        simpa [maskGe] using hi
      have hz : z₁ = z₂ := congrArg Prod.snd h
      exact Prod.ext hv hz
    have hf₂ : Function.Injective
        (fun x : (Fin n → Y) × Z ↦ ((maskGe s x.1, x.2), x.1)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg (fun t ↦ t.1.2) h)
    calc
      PMF.entropy (M 0) = PMF.entropy p := PMF.entropy_map_of_injective p hf₁
      _ = PMF.entropy (p.map fun x ↦ ((maskGe s x.1, x.2), x.1)) :=
        (PMF.entropy_map_of_injective p hf₂).symm
  have hstep : ∀ k : Fin s,
      PMF.conditionalEntropy
        (p.map fun x ↦ ((maskGt k.val x.1, x.2),
          x.1 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩)) =
        PMF.entropy (M k.val) - PMF.entropy (M (k.val + 1)) := by
    intro k
    let kn : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩
    let pK := p.map fun x ↦ ((maskGt k.val x.1, x.2), x.1 kn)
    have hfst : pK.map Prod.fst = M (k.val + 1) := by
      dsimp [pK, M]
      rw [PMF.map_comp]
      rfl
    let stepFn : ((Fin n → Option Y) × Z) × Y → (Fin n → Option Y) × Z :=
      fun t ↦ (Function.update t.1.1 kn (some t.2), t.1.2)
    have hcomp : ∀ v : Fin n → Y,
        Function.update (maskGt k.val v) kn (some (v kn)) = maskGe k.val v := by
      intro v
      funext i
      by_cases hki : i = kn
      · subst hki; simp [Function.update, maskGe, kn]
      · have hne : i.val ≠ k.val := fun h ↦ hki (Fin.ext h)
        have hgt_iff : k.val < i.val ↔ k.val ≤ i.val := by omega
        simp [Function.update, hki, maskGt, maskGe, hgt_iff]
    have hpush : M k.val = pK.map stepFn := by
      dsimp [M, pK]
      rw [PMF.map_comp]
      refine congrArg (fun f ↦ p.map f) ?_
      funext ⟨v, z⟩
      exact Prod.ext (hcomp v).symm rfl
    have hinj : Set.InjOn stepFn pK.support := by
      rintro ⟨⟨vOpt₁, z₁⟩, y₁⟩ h₁ ⟨⟨vOpt₂, z₂⟩, y₂⟩ h₂ heq
      obtain ⟨⟨v₁, _⟩, _, h1eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
      obtain ⟨⟨v₂, _⟩, _, h2eq⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
      have h1none : vOpt₁ kn = none := by
        have hv : maskGt k.val v₁ = vOpt₁ := congrArg (fun t ↦ t.1.1) h1eq
        rw [← hv]; simp [maskGt, kn]
      have h2none : vOpt₂ kn = none := by
        have hv : maskGt k.val v₂ = vOpt₂ := congrArg (fun t ↦ t.1.1) h2eq
        rw [← hv]; simp [maskGt, kn]
      have hupd : Function.update vOpt₁ kn (some y₁) = Function.update vOpt₂ kn (some y₂) :=
        congrArg Prod.fst heq
      have hy : y₁ = y₂ := by
        have hk := congrFun hupd kn
        simpa [Function.update] using hk
      have hv : vOpt₁ = vOpt₂ := by
        funext i
        by_cases hki : i = kn
        · subst hki; rw [h1none, h2none]
        · have hi := congrFun hupd i
          simpa [Function.update, hki] using hi
      have hz : z₁ = z₂ := congrArg Prod.snd heq
      simp only [Prod.mk.injEq]
      exact ⟨⟨hv, hz⟩, hy⟩
    have hH : PMF.entropy (M k.val) = PMF.entropy pK := by
      rw [hpush]
      exact PMF.entropy_map_of_injOn pK hinj
    rw [PMF.conditionalEntropy, hfst, ← hH]
  simp_rw [hstep]
  have hteles : ∀ m : ℕ, m ≤ s →
      (∑ i ∈ Finset.range m, (PMF.entropy (M i) - PMF.entropy (M (i + 1)))) =
        PMF.entropy (M 0) - PMF.entropy (M m) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      ring
  have hfin : (∑ k : Fin s, (PMF.entropy (M k.val) - PMF.entropy (M (k.val + 1)))) =
      ∑ i ∈ Finset.range s, (PMF.entropy (M i) - PMF.entropy (M (i + 1))) :=
    Fin.sum_univ_eq_sum_range (fun i ↦ PMF.entropy (M i) - PMF.entropy (M (i + 1))) s
  rw [hfin, hteles s le_rfl, hM0, PMF.conditionalEntropy]
  have hfst_eq : ((p.map fun x ↦ ((maskGe s x.1, x.2), x.1)).map Prod.fst) = M s := by
    dsimp [M]; rw [PMF.map_comp]; rfl
  rw [hfst_eq]

/-- The product distribution `p(x, y)` on `Xⁿ × Yⁿ` sampling each coordinate `(xᵢ, yᵢ)` uniformly
at random subject to `g(xᵢ, yᵢ) = zᵢ` (for a balanced gadget `g` taking both values). -/
noncomputable def conditionedProdPMF {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (z : BitString n)
    (hpos : ∀ b : Bool, 0 < (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card) :
    PMF ((Fin n → X) × (Fin n → Y)) := by
  classical
  let countVal : Bool → ℕ := fun b ↦
    (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card
  let wCoord : Bool → X → Y → ℝ := fun b x y ↦
    if g x y = b then (1 : ℝ) / (countVal b : ℝ) else 0
  have hwSum : ∀ b : Bool, ∑ xy : X × Y, wCoord b xy.1 xy.2 = 1 := by
    intro b
    unfold wCoord
    have hfilt : (∑ xy : X × Y, if g xy.1 xy.2 = b then (1 : ℝ) / (countVal b : ℝ) else 0) =
        ∑ _xy ∈ Finset.univ.filter (fun xy : X × Y ↦ g xy.1 xy.2 = b),
          ((1 : ℝ) / (countVal b : ℝ)) :=
      (Finset.sum_filter _ _).symm
    have hbpos : (countVal b : ℝ) ≠ 0 := by exact_mod_cast (hpos b).ne'
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hbpos]
  refine pmfOfReal (fun uv ↦ ∏ i : Fin n, wCoord (z i) (uv.1 i) (uv.2 i)) ?_ ?_
  · intro uv
    exact Finset.prod_nonneg fun i _ ↦ by
      unfold wCoord; split_ifs <;> positivity
  · let eProd : (Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y) :=
      { toFun := fun uv i ↦ (uv.1 i, uv.2 i)
        invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine (Fintype.sum_equiv eProd
      (fun uv ↦ ∏ i : Fin n, wCoord (z i) (uv.1 i) (uv.2 i))
      (fun w : Fin n → X × Y ↦ ∏ i : Fin n, wCoord (z i) (w i).1 (w i).2)
      (fun _ ↦ rfl)).trans ?_
    rw [← Fintype.prod_sum fun i (xy : X × Y) ↦ wCoord (z i) xy.1 xy.2]
    simp [hwSum]

/-- Conditioning `p` on a rectangle `Rect` of positive mass. -/
noncomputable def rectCondPMF {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p : PMF (Ω₁ × Ω₂)) (Rect : Finset Ω₁ × Finset Ω₂)
    (hmass : 0 < ∑ uv ∈ Rect.1 ×ˢ Rect.2, (p uv).toReal) : PMF (Ω₁ × Ω₂) := by
  classical
  let M : ℝ := ∑ uv ∈ Rect.1 ×ˢ Rect.2, (p uv).toReal
  refine pmfOfReal (fun uv ↦ if uv ∈ Rect.1 ×ˢ Rect.2 then (p uv).toReal / M else 0) ?_ ?_
  · intro uv
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hmass.le
    · exact le_rfl
  · rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun uv : Ω₁ × Ω₂ ↦ uv ∈ Rect.1 ×ˢ Rect.2) =
        Rect.1 ×ˢ Rect.2 := by ext uv; simp
    rw [hfilt, ← Finset.sum_div]
    exact div_self hmass.ne'

private theorem conditionedProdPMF_toReal {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (z : BitString n)
    (hpos : ∀ b : Bool, 0 < (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card)
    (uv : (Fin n → X) × (Fin n → Y)) :
    (conditionedProdPMF g z hpos uv).toReal =
      ∏ i : Fin n,
        if g (uv.1 i) (uv.2 i) = z i then
          (1 : ℝ) / ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ)
        else 0 := by
  classical
  unfold conditionedProdPMF
  rw [pmfOfReal_toReal]

private theorem conditionedProdPMF_support_eq {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (z : BitString n)
    (hpos : ∀ b : Bool, 0 < (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card)
    (uv : (Fin n → X) × (Fin n → Y)) (huv : uv ∈ (conditionedProdPMF g z hpos).support)
    (i : Fin n) : g (uv.1 i) (uv.2 i) = z i := by
  classical
  have hgt : 0 < (conditionedProdPMF g z hpos uv).toReal :=
    ENNReal.toReal_pos huv (PMF.apply_ne_top _ _)
  rw [conditionedProdPMF_toReal] at hgt
  by_contra hne
  have h0 : (∏ j : Fin n,
      if g (uv.1 j) (uv.2 j) = z j then
        (1 : ℝ) / ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z j).card : ℝ)
      else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne])
  linarith

private theorem rectCondPMF_toReal {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq Ω₁] [DecidableEq Ω₂]
    (p : PMF (Ω₁ × Ω₂)) (Rect : Finset Ω₁ × Finset Ω₂)
    (hmass : 0 < ∑ uv ∈ Rect.1 ×ˢ Rect.2, (p uv).toReal) (uv : Ω₁ × Ω₂) :
    (rectCondPMF p Rect hmass uv).toReal =
      if uv ∈ Rect.1 ×ˢ Rect.2 then
        (p uv).toReal / (∑ ab ∈ Rect.1 ×ˢ Rect.2, (p ab).toReal)
      else 0 := by
  unfold rectCondPMF
  rw [pmfOfReal_toReal]
  by_cases h : uv ∈ Rect.1 ×ˢ Rect.2 <;> simp [h]

private theorem mem_support_rectCondPMF {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p : PMF (Ω₁ × Ω₂)) (Rect : Finset Ω₁ × Finset Ω₂)
    (hmass : 0 < ∑ uv ∈ Rect.1 ×ˢ Rect.2, (p uv).toReal) {uv : Ω₁ × Ω₂} :
    uv ∈ (rectCondPMF p Rect hmass).support ↔
      uv.1 ∈ Rect.1 ∧ uv.2 ∈ Rect.2 ∧ uv ∈ p.support := by
  classical
  constructor
  · intro huv
    have hgt : 0 < (rectCondPMF p Rect hmass uv).toReal :=
      ENNReal.toReal_pos huv (PMF.apply_ne_top _ _)
    rw [rectCondPMF_toReal] at hgt
    split_ifs at hgt with hmem
    · have hppos : 0 < (p uv).toReal := (div_pos_iff_of_pos_right hmass).mp hgt
      have hpsupp : uv ∈ p.support := by
        rw [PMF.mem_support_iff]
        intro h0
        simp [h0] at hppos
      exact ⟨(Finset.mem_product.mp hmem).1, (Finset.mem_product.mp hmem).2, hpsupp⟩
    · linarith
  · rintro ⟨h1, h2, hsupp⟩
    have hppos : 0 < (p uv).toReal := ENNReal.toReal_pos hsupp (PMF.apply_ne_top _ _)
    have hgt : 0 < (rectCondPMF p Rect hmass uv).toReal := by
      have hmem : uv ∈ Rect.1 ×ˢ Rect.2 := Finset.mem_product.mpr ⟨h1, h2⟩
      rw [rectCondPMF_toReal]
      simp only [hmem, ↓reduceIte]
      exact div_pos hppos hmass
    rw [PMF.mem_support_iff]
    intro h0
    simp [h0] at hgt

/-- Core KL-divergence lower bound for `H(X | X_{>s}, Y)` in the proof of Claim
`claim:subadditivity` (`arXiv:2503.24351`, Section 3). -/
private theorem conditionalEntropy_prefix_ge {n s : ℕ} (hsn : s ≤ n)
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (g : X → Y → Bool) (z : BitString n) (r : ℕ) (hrpos : 1 ≤ r)
    (hbal : ∀ b : Bool, Fintype.card X * Fintype.card Y ≤
      4 * r * (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card)
    (hpos : ∀ b : Bool, 0 < (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card)
    (Rect : Finset (Fin n → X) × Finset (Fin n → Y)) (T : ℝ)
    (hRmass : (2 : ℝ) ^ (-T) ≤
      ∑ uv ∈ Rect.1 ×ˢ Rect.2, (conditionedProdPMF g z hpos uv).toReal) :
    let p := conditionedProdPMF g z hpos
    let hmass : 0 < ∑ uv ∈ Rect.1 ×ˢ Rect.2, (p uv).toReal :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hRmass
    let pR := rectCondPMF p Rect hmass
    (s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T ≤
      PMF.conditionalEntropy (pR.map fun uv ↦ ((maskGe s uv.1, uv.2), uv.1)) := by
  classical
  intro p hmass pR
  have hXpos : 0 < Fintype.card X := Fintype.card_pos
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos
  have hXr : (0 : ℝ) < Fintype.card X := by exact_mod_cast hXpos
  have hYr : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hYpos
  have hrr : (0 : ℝ) < r := by exact_mod_cast hrpos
  have h4r : (0 : ℝ) < 4 * (r : ℝ) := by positivity
  let p' : PMF ((Fin n → X) × (Fin n → Y)) := by
    let wCoord' : Fin n → X → Y → ℝ := fun i x y ↦
      if i.val < s then ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹
      else if g x y = z i then
        (1 : ℝ) / ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ)
      else 0
    have hwSum' : ∀ i : Fin n, ∑ xy : X × Y, wCoord' i xy.1 xy.2 = 1 := by
      intro i
      dsimp [wCoord']
      split_ifs with his
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
          mul_inv_cancel₀ (mul_ne_zero hXr.ne' hYr.ne')]
      · have hfilt : (∑ xy : X × Y, if g xy.1 xy.2 = z i then
            (1 : ℝ) / ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ)
            else 0) =
          ∑ _xy ∈ Finset.univ.filter (fun xy : X × Y ↦ g xy.1 xy.2 = z i),
            ((1 : ℝ) / ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ)) :=
          (Finset.sum_filter _ _).symm
        have hcne : ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ) ≠ 0 := by
          exact_mod_cast (hpos (z i)).ne'
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hcne]
    refine pmfOfReal (fun uv ↦ ∏ i : Fin n, wCoord' i (uv.1 i) (uv.2 i)) ?_ ?_
    · intro uv
      exact Finset.prod_nonneg fun i _ ↦ by
        dsimp [wCoord']; split_ifs <;> positivity
    · let eProd : (Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y) :=
        { toFun := fun uv i ↦ (uv.1 i, uv.2 i)
          invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine (Fintype.sum_equiv eProd
        (fun uv ↦ ∏ i : Fin n, wCoord' i (uv.1 i) (uv.2 i))
        (fun w : Fin n → X × Y ↦ ∏ i : Fin n, wCoord' i (w i).1 (w i).2)
        (fun _ ↦ rfl)).trans ?_
      rw [← Fintype.prod_sum fun i (xy : X × Y) ↦ wCoord' i xy.1 xy.2]
      simp [hwSum']
  let qR := pR.map fun uv ↦ (maskGe s uv.1, uv.2)
  let q' := p'.map fun uv ↦ (maskGe s uv.1, uv.2)
  -- Key identity: `q'(maskGe s x, y) = |X|^s * p'(x, y)` for every `(x, y)`.
  have hq'_eq : ∀ uv : (Fin n → X) × (Fin n → Y),
      (q' (maskGe s uv.1, uv.2)).toReal = (Fintype.card X : ℝ) ^ s * (p' uv).toReal := by
    intro ⟨u, v⟩
    dsimp [q']
    rw [PMF.map_apply_toReal]
    have hfiber : (∑ ab : (Fin n → X) × (Fin n → Y),
        if (maskGe s u, v) = (maskGe s ab.1, ab.2) then (p' ab).toReal else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n → X ↦ maskGe s a = maskGe s u),
          (p' (a, v)).toReal := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin n → X,
          (∑ b : Fin n → Y,
            if (maskGe s u, v) = (maskGe s a, b) then (p' (a, b)).toReal else 0) =
          if maskGe s a = maskGe s u then (p' (a, v)).toReal else 0 := by
        intro a
        rw [Finset.sum_eq_single v]
        · by_cases ha : maskGe s a = maskGe s u
          · simp [ha]
          · simp [ha, Ne.symm ha]
        · intro b _ hbv
          simp [hbv.symm]
        · intro hnot; exact absurd (Finset.mem_univ v) hnot
      simp_rw [hinner, Finset.sum_filter]
    rw [hfiber]
    have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin n → X ↦ maskGe s a = maskGe s u),
        (p' (a, v)).toReal = (p' (u, v)).toReal := by
      intro a ha
      have hmask : maskGe s a = maskGe s u := (Finset.mem_filter.mp ha).2
      dsimp [p']
      rw [pmfOfReal_toReal, pmfOfReal_toReal]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases his : i.val < s
      · simp [his]
      · have hge : s ≤ i.val := not_lt.mp his
        have hi := congrFun hmask i
        simp only [maskGe, hge, ↓reduceIte, Option.some.injEq] at hi
        simp [his, hi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let eFib : {a : Fin n → X // maskGe s a = maskGe s u} ≃ (Fin s → X) :=
      { toFun := fun a k ↦ a.1 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩
        invFun := fun f ↦
          ⟨fun i ↦ if hi : i.val < s then f ⟨i.val, hi⟩ else u i, by
            funext i
            by_cases hi : s ≤ i.val
            · have hnot : ¬i.val < s := not_lt.mpr hi
              simp [maskGe, hi, hnot]
            · simp [maskGe, hi]⟩
        left_inv := fun a ↦ by
          apply Subtype.ext
          funext i
          by_cases hi : i.val < s
          · simp [hi]
          · have hge : s ≤ i.val := not_lt.mp hi
            have hm := congrFun a.2 i
            simp only [maskGe, hge, ↓reduceIte, Option.some.injEq] at hm
            simp [hi, hm]
        right_inv := fun f ↦ by
          funext k
          simp [k.isLt] }
    have hcard : (Finset.univ.filter fun a : Fin n → X ↦ maskGe s a = maskGe s u).card =
        Fintype.card X ^ s := by
      rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hcard
  -- Pointwise density ratio: `p(u, v) ≤ (4 * r)^s * p'(u, v)`.
  have hp_le_p' : ∀ uv : (Fin n → X) × (Fin n → Y),
      (p uv).toReal ≤ (4 * (r : ℝ)) ^ s * (p' uv).toReal := by
    intro uv
    dsimp [p, p']
    rw [conditionedProdPMF_toReal, pmfOfReal_toReal]
    let Slt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
    have hSlt_card : Slt.card = s := by
      let e : Fin s ≃ Slt :=
        { toFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hsn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
          invFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
          left_inv := fun k ↦ by ext; rfl
          right_inv := fun i ↦ by ext; rfl }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    have hpow : (4 * (r : ℝ)) ^ s = ∏ i : Fin n, if i.val < s then 4 * (r : ℝ) else 1 := by
      rw [← Finset.prod_filter, Finset.prod_const, hSlt_card]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by split_ifs <;> positivity) fun i _ ↦ ?_
    by_cases his : i.val < s
    · simp only [his, ↓reduceIte]
      split_ifs with hg
      · have hcnt_pos : (0 : ℝ) <
            ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ) := by
          exact_mod_cast hpos (z i)
        have hbal_r : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
            4 * (r : ℝ) *
              ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ) := by
          exact_mod_cast hbal (z i)
        have hle : (1 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
            (4 * (r : ℝ)) *
              ((Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = z i).card : ℝ) := by
          simpa using hbal_r
        have hdiv := (div_le_div_iff₀ hcnt_pos (mul_pos hXr hYr)).mpr hle
        simpa [one_div, div_eq_mul_inv] using hdiv
      · positivity
    · simp only [his, ↓reduceIte, one_mul, le_refl]
  -- Support inclusion `qR.support ⊆ q'.support`.
  have hsupp_q : qR.support ⊆ q'.support := by
    intro w hw
    obtain ⟨uv, huvR, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    have huvp : uv ∈ p.support := ((mem_support_rectCondPMF p Rect hmass).mp huvR).2.2
    have hppos : 0 < (p uv).toReal := ENNReal.toReal_pos huvp (PMF.apply_ne_top _ _)
    have hp'pos : 0 < (p' uv).toReal := by
      have hle := hp_le_p' uv
      by_contra h0
      have hle0 : (p' uv).toReal ≤ 0 := not_lt.mp h0
      have hmul0 : (4 * (r : ℝ)) ^ s * (p' uv).toReal ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
      linarith
    have hq'pos : 0 < (q' (maskGe s uv.1, uv.2)).toReal := by
      rw [hq'_eq uv]; positivity
    rw [PMF.mem_support_iff]
    intro h0
    simp [h0] at hq'pos
  have hkl : 0 ≤ klDivBits qR q' := claim_kl_nonneg hsupp_q
  -- Express `PMF.conditionalEntropy` via `pR` and `qR`.
  have hH_eq : PMF.conditionalEntropy (pR.map fun uv ↦ ((maskGe s uv.1, uv.2), uv.1)) =
      PMF.entropy pR - PMF.entropy qR := by
    rw [PMF.conditionalEntropy]
    have hf1 : Function.Injective
        (fun uv : (Fin n → X) × (Fin n → Y) ↦ ((maskGe s uv.1, uv.2), uv.1)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg (fun t ↦ t.1.2) h)
    have hfst : ((pR.map fun uv ↦ ((maskGe s uv.1, uv.2), uv.1)).map Prod.fst) = qR := by
      dsimp [qR]; rw [PMF.map_comp]; rfl
    rw [PMF.entropy_map_of_injective pR hf1, hfst]
  rw [hH_eq, PMF.entropy_eq_sum_surprisal, PMF.entropy_map_eq_sum]
  have hkl_sum : klDivBits qR q' =
      ∑ uv : (Fin n → X) × (Fin n → Y),
        (pR uv).toReal * Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal /
          (q' (maskGe s uv.1, uv.2)).toReal) := by
    rw [klDivBits_eq_sum_logb]
    exact PMF.sum_map_mul pR (fun uv ↦ (maskGe s uv.1, uv.2))
      (fun w ↦ Real.logb 2 ((qR w).toReal / (q' w).toReal))
  have hdiff_eq :
      (∑ uv : (Fin n → X) × (Fin n → Y), (pR uv).toReal * PMF.surprisal pR uv) -
        (∑ uv : (Fin n → X) × (Fin n → Y),
          (pR uv).toReal * PMF.surprisal qR (maskGe s uv.1, uv.2)) =
      ∑ uv : (Fin n → X) × (Fin n → Y),
        (pR uv).toReal * Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal / (pR uv).toReal) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    by_cases huv : uv ∈ pR.support
    · have hpRpos : 0 < (pR uv).toReal := ENNReal.toReal_pos huv (PMF.apply_ne_top _ _)
      have hqRmem : (maskGe s uv.1, uv.2) ∈ qR.support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨uv, huv, rfl⟩
      have hqRpos : 0 < (qR (maskGe s uv.1, uv.2)).toReal :=
        ENNReal.toReal_pos hqRmem (PMF.apply_ne_top _ _)
      simp only [PMF.surprisal, Real.logb_div hqRpos.ne' hpRpos.ne']
      ring
    · have hpR0 : (pR uv).toReal = 0 := by
        rw [PMF.mem_support_iff, not_not] at huv
        simp [huv]
      simp [hpR0]
  rw [hdiff_eq]
  have hterm_ge : ∀ uv : (Fin n → X) × (Fin n → Y),
      (pR uv).toReal *
          ((s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T +
            Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal /
              (q' (maskGe s uv.1, uv.2)).toReal)) ≤
        (pR uv).toReal * Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal / (pR uv).toReal) := by
    intro uv
    by_cases huv : uv ∈ pR.support
    · have hpRpos : 0 < (pR uv).toReal := ENNReal.toReal_pos huv (PMF.apply_ne_top _ _)
      have hqRmem : (maskGe s uv.1, uv.2) ∈ qR.support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨uv, huv, rfl⟩
      have hqRpos : 0 < (qR (maskGe s uv.1, uv.2)).toReal :=
        ENNReal.toReal_pos hqRmem (PMF.apply_ne_top _ _)
      have hq'pos : 0 < (q' (maskGe s uv.1, uv.2)).toReal :=
        ENNReal.toReal_pos (hsupp_q hqRmem) (PMF.apply_ne_top _ _)
      have hrect_uv : uv ∈ Rect.1 ×ˢ Rect.2 := by
        have h := (mem_support_rectCondPMF p Rect hmass).mp huv
        exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩
      have hp_uv_pos : 0 < (p uv).toReal :=
        ENNReal.toReal_pos ((mem_support_rectCondPMF p Rect hmass).mp huv).2.2
          (PMF.apply_ne_top _ _)
      have hpR_def : (pR uv).toReal =
          (p uv).toReal / (∑ ab ∈ Rect.1 ×ˢ Rect.2, (p ab).toReal) := by
        dsimp [pR]
        rw [rectCondPMF_toReal]
        simp only [hrect_uv, ↓reduceIte]
      have hratio : (2 : ℝ) ^ (-T) * ((Fintype.card X : ℝ) / (4 * (r : ℝ))) ^ s *
            ((qR (maskGe s uv.1, uv.2)).toReal / (q' (maskGe s uv.1, uv.2)).toReal) ≤
          (qR (maskGe s uv.1, uv.2)).toReal / (pR uv).toReal := by
        rw [hpR_def, hq'_eq uv]
        have hp'pos : 0 < (p' uv).toReal := by
          have h := hq'pos; rw [hq'_eq uv] at h
          exact pos_of_mul_pos_right h (by positivity)
        have hstep1 : (p uv).toReal ≤ (4 * (r : ℝ)) ^ s * (p' uv).toReal := hp_le_p' uv
        have h1 : (2 : ℝ) ^ (-T) / ((4 * (r : ℝ)) ^ s * (p' uv).toReal) ≤
            (∑ ab ∈ Rect.1 ×ˢ Rect.2, (p ab).toReal) / (p uv).toReal := by
          rw [div_le_div_iff₀ (by positivity) hp_uv_pos]
          exact mul_le_mul hRmass hstep1 hp_uv_pos.le hmass.le
        have h2 := mul_le_mul_of_nonneg_left h1 hqRpos.le
        have hL : (qR (maskGe s uv.1, uv.2)).toReal *
              ((2 : ℝ) ^ (-T) / ((4 * (r : ℝ)) ^ s * (p' uv).toReal)) =
            (2 : ℝ) ^ (-T) * ((Fintype.card X : ℝ) / (4 * (r : ℝ))) ^ s *
              ((qR (maskGe s uv.1, uv.2)).toReal /
                ((Fintype.card X : ℝ) ^ s * (p' uv).toReal)) := by
          rw [div_pow]
          field_simp [hXr.ne', h4r.ne', hp'pos.ne']
        have hR : (qR (maskGe s uv.1, uv.2)).toReal *
              ((∑ ab ∈ Rect.1 ×ˢ Rect.2, (p ab).toReal) / (p uv).toReal) =
            (qR (maskGe s uv.1, uv.2)).toReal /
              ((p uv).toReal / (∑ ab ∈ Rect.1 ×ˢ Rect.2, (p ab).toReal)) := by
          field_simp [hp_uv_pos.ne', hmass.ne']
        linarith
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hratio
      have hlogL : Real.logb 2 ((2 : ℝ) ^ (-T) * ((Fintype.card X : ℝ) / (4 * (r : ℝ))) ^ s *
            ((qR (maskGe s uv.1, uv.2)).toReal / (q' (maskGe s uv.1, uv.2)).toReal)) =
          (s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T +
            Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal /
              (q' (maskGe s uv.1, uv.2)).toReal) := by
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_pow]
        ring
      rw [hlogL] at hlog
      exact mul_le_mul_of_nonneg_left hlog hpRpos.le
    · have hpR0 : (pR uv).toReal = 0 := by
        rw [PMF.mem_support_iff, not_not] at huv
        simp [huv]
      simp [hpR0]
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun uv _ ↦ hterm_ge uv
  have hsumL : (∑ uv : (Fin n → X) × (Fin n → Y),
      (pR uv).toReal *
        ((s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T +
          Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal /
            (q' (maskGe s uv.1, uv.2)).toReal))) =
      (s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T + klDivBits qR q' := by
    have hsplit : ∀ uv : (Fin n → X) × (Fin n → Y),
        (pR uv).toReal *
            ((s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T +
              Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal /
                (q' (maskGe s uv.1, uv.2)).toReal)) =
          (pR uv).toReal * ((s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T) +
          (pR uv).toReal * Real.logb 2 ((qR (maskGe s uv.1, uv.2)).toReal /
            (q' (maskGe s uv.1, uv.2)).toReal) := fun uv ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul, hkl_sum]
  rw [hsumL] at hsum_ge
  linarith

/-- **Claim `claim:subadditivity`** (`arXiv:2503.24351`, Section 3): for the conditioned product
distribution `p(x, y | R)` with `p(R) ≥ 2 ^ (-T)` over a balanced gadget `g`,
`∑_{i ∈ [s]} (H(Xᵢ | X_{<i}, X_{>s}, Y_{>i}) + H(Yᵢ | X_{<i}, X_{>s}, Y_{>i})) ≥`
`s · log₂(|X| · |Y| / (4 · rk_R(g))²) - 2T`. -/
theorem claim_subadditivity (R : Type*) [Field R] {n s : ℕ} (hsn : s ≤ n)
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (g : X → Y → Bool) (z : BitString n)
    (hbal : ∀ b : Bool, Fintype.card X * Fintype.card Y ≤
      4 * max 1 (communicationMatrix R g).rank *
        (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card)
    (hpos : ∀ b : Bool, 0 < (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card)
    (Rect : Finset (Fin n → X) × Finset (Fin n → Y)) (T : ℝ)
    (hRmass : (2 : ℝ) ^ (-T) ≤
      ∑ uv ∈ Rect.1 ×ˢ Rect.2, (conditionedProdPMF g z hpos uv).toReal) :
    let hmass : 0 < ∑ uv ∈ Rect.1 ×ˢ Rect.2, (conditionedProdPMF g z hpos uv).toReal :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hRmass
    let pR := rectCondPMF (conditionedProdPMF g z hpos) Rect hmass
    (s : ℝ) * Real.logb 2
        (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
          (4 * (max 1 (communicationMatrix R g).rank : ℝ)) ^ 2) - 2 * T ≤
      ∑ i : Fin s,
        (PMF.conditionalEntropy
           (pR.map fun uv ↦
             ((maskLt i.val uv.1, maskGe s uv.1, maskGt i.val uv.2),
               uv.1 ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩)) +
         PMF.conditionalEntropy
           (pR.map fun uv ↦
             ((maskLt i.val uv.1, maskGe s uv.1, maskGt i.val uv.2),
               uv.2 ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩))) := by
  classical
  intro hmass pR
  let r := max 1 (communicationMatrix R g).rank
  have hrpos : 1 ≤ r := le_max_left 1 _
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have h4r : (0 : ℝ) < 4 * (r : ℝ) := by positivity
  -- Step 1: Bound the X-sum via prefix chain rule + conditioning drop + KL lower bound.
  have hX_kl := conditionalEntropy_prefix_ge hsn g z r hrpos hbal hpos Rect T hRmass
  have hX_chain := sum_conditionalEntropy_maskLt_prefix hsn pR
  have hX_sum :
      (s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) - T ≤
        ∑ i : Fin s,
          PMF.conditionalEntropy
            (pR.map fun uv ↦
              ((maskLt i.val uv.1, maskGe s uv.1, maskGt i.val uv.2),
                uv.1 ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩)) := by
    refine hX_kl.trans ?_
    rw [← hX_chain]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let obs : (Fin n → Option X) × (Fin n → Option X) × (Fin n → Y) →
        (Fin n → Option X) × (Fin n → Option X) × (Fin n → Option Y) :=
      fun t ↦ (t.1, t.2.1, maskGt i.val t.2.2)
    have hdrop := PMF.conditionalEntropy_map_fst_ge
      (pR.map fun uv ↦ ((maskLt i.val uv.1, maskGe s uv.1, uv.2),
        uv.1 ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩)) obs
    rw [PMF.map_comp] at hdrop
    exact hdrop
  -- Step 2: Symmetrically bound the Y-sum by swapping `X` and `Y` in `g`.
  let gSwap : Y → X → Bool := fun y x ↦ g x y
  have hcnt_swap : ∀ b : Bool,
      (Finset.univ.filter fun yx : Y × X ↦ gSwap yx.1 yx.2 = b).card =
        (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card := by
    intro b
    refine Finset.card_equiv (Equiv.prodComm Y X) fun ⟨y, x⟩ ↦ ?_
    simp [gSwap]
  have hbal_swap : ∀ b : Bool, Fintype.card Y * Fintype.card X ≤
      4 * r * (Finset.univ.filter fun yx : Y × X ↦ gSwap yx.1 yx.2 = b).card := by
    intro b; rw [hcnt_swap b, mul_comm]; exact hbal b
  have hpos_swap : ∀ b : Bool,
      0 < (Finset.univ.filter fun yx : Y × X ↦ gSwap yx.1 yx.2 = b).card := by
    intro b; rw [hcnt_swap b]; exact hpos b
  let RectSwap : Finset (Fin n → Y) × Finset (Fin n → X) := (Rect.2, Rect.1)
  let eSwap : (Fin n → X) × (Fin n → Y) ≃ (Fin n → Y) × (Fin n → X) := Equiv.prodComm _ _
  have hpSwap_eq : (conditionedProdPMF g z hpos).map eSwap =
      conditionedProdPMF gSwap z hpos_swap := by
    ext ⟨v, u⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.map_equiv_apply _ eSwap]
    change (conditionedProdPMF g z hpos (u, v)).toReal =
      (conditionedProdPMF gSwap z hpos_swap (v, u)).toReal
    rw [conditionedProdPMF_toReal, conditionedProdPMF_toReal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [gSwap, hcnt_swap]
  have hRmass_swap : (2 : ℝ) ^ (-T) ≤
      ∑ vu ∈ RectSwap.1 ×ˢ RectSwap.2, (conditionedProdPMF gSwap z hpos_swap vu).toReal := by
    have hsum_eq : (∑ vu ∈ RectSwap.1 ×ˢ RectSwap.2,
        (conditionedProdPMF gSwap z hpos_swap vu).toReal) =
        ∑ uv ∈ Rect.1 ×ˢ Rect.2, (conditionedProdPMF g z hpos uv).toReal := by
      refine Finset.sum_equiv eSwap.symm (fun ⟨v, u⟩ ↦ by
        simp [eSwap, RectSwap, and_comm]) (fun ⟨v, u⟩ _ ↦ ?_)
      rw [← hpSwap_eq, PMF.map_equiv_apply _ eSwap]
    rwa [hsum_eq]
  have hY_kl := conditionalEntropy_prefix_ge hsn gSwap z r hrpos hbal_swap hpos_swap
    RectSwap T hRmass_swap
  dsimp only at hY_kl
  have hpR_swap : pR.map eSwap =
      rectCondPMF (conditionedProdPMF gSwap z hpos_swap) RectSwap
        (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hRmass_swap) := by
    ext ⟨v, u⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.map_equiv_apply _ eSwap]
    change (pR (u, v)).toReal = _
    dsimp [pR]
    rw [rectCondPMF_toReal, rectCondPMF_toReal]
    have hsum_eq : (∑ ab ∈ RectSwap.1 ×ˢ RectSwap.2,
        (conditionedProdPMF gSwap z hpos_swap ab).toReal) =
        ∑ ab ∈ Rect.1 ×ˢ Rect.2, (conditionedProdPMF g z hpos ab).toReal := by
      refine Finset.sum_equiv eSwap.symm (fun ⟨v', u'⟩ ↦ by
        simp [eSwap, RectSwap, and_comm]) (fun ⟨v', u'⟩ _ ↦ ?_)
      rw [← hpSwap_eq, PMF.map_equiv_apply _ eSwap]
    have hpt : (conditionedProdPMF gSwap z hpos_swap (v, u)).toReal =
        (conditionedProdPMF g z hpos (u, v)).toReal := by
      rw [← hpSwap_eq, PMF.map_equiv_apply _ eSwap]; rfl
    have hmem_iff : (u, v) ∈ Rect.1 ×ˢ Rect.2 ↔ (v, u) ∈ RectSwap.1 ×ˢ RectSwap.2 := by
      simp [RectSwap, and_comm]
    rw [hsum_eq, hpt]
    by_cases h : (u, v) ∈ Rect.1 ×ˢ Rect.2
    · simp only [h, hmem_iff.mp h, ↓reduceIte]
    · simp only [h, mt hmem_iff.mpr h, ↓reduceIte]
  have hY_chain := sum_conditionalEntropy_maskGt_prefix hsn (pR.map eSwap)
  have hY_sum :
      (s : ℝ) * Real.logb 2 ((Fintype.card Y : ℝ) / (4 * (r : ℝ))) - T ≤
        ∑ i : Fin s,
          PMF.conditionalEntropy
            (pR.map fun uv ↦
              ((maskLt i.val uv.1, maskGe s uv.1, maskGt i.val uv.2),
                uv.2 ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩)) := by
    rw [← hpR_swap] at hY_kl
    refine hY_kl.trans ?_
    rw [← hY_chain]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let obs : (Fin n → Option Y) × (Fin n → X) →
        (Fin n → Option X) × (Fin n → Option X) × (Fin n → Option Y) :=
      fun t ↦ (maskLt i.val t.2, maskGe s t.2, t.1)
    have hdrop := PMF.conditionalEntropy_map_fst_ge
      ((pR.map eSwap).map fun vu ↦ ((maskGt i.val vu.1, vu.2),
        vu.1 ⟨i.val, lt_of_lt_of_le i.isLt hsn⟩)) obs
    refine hdrop.trans_eq ?_
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  -- Combine X and Y bounds.
  have hlog_add :
      Real.logb 2 (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * (r : ℝ)) ^ 2) =
        Real.logb 2 ((Fintype.card X : ℝ) / (4 * (r : ℝ))) +
          Real.logb 2 ((Fintype.card Y : ℝ) / (4 * (r : ℝ))) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hr_cast : (max 1 ((communicationMatrix R g).rank : ℝ)) = (r : ℝ) := by
    simp [r]
  rw [Finset.sum_add_distrib, hr_cast, hlog_add]
  linarith

/-! ## 2. Lemma 1 (`lem:dense-rectangle`): Dense Monochromatic Rectangle Extraction -/

/-- Multiplicative form of **Lemma 1 (`lem:dense-rectangle`)** (`arXiv:2503.24351`) over any field
`R` and any finite monochromatic rectangle cover `Cover` of `f ∘ g`. -/
theorem dense_monochromatic_rectangle_mul (R : Type*) [Field R] {n : ℕ} (f : BooleanFunction n)
    (hs_pos : 1 ≤ BitString.sensitivity f) {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (g : X → Y → Bool)
    (Cover : Finset (Finset (Fin n → X) × Finset (Fin n → Y)))
    (hcov : ∀ x : Fin n → X, ∀ y : Fin n → Y, ∃ rect ∈ Cover, x ∈ rect.1 ∧ y ∈ rect.2)
    (hmono : ∀ rect ∈ Cover, IsMonoFinRect (composeGadget f g) rect.1 rect.2) :
    ∃ A : Finset X, ∃ B : Finset Y,
      A.Nonempty ∧ B.Nonempty ∧
      IsMonoFinRect g A B ∧
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ BitString.sensitivity f ≤
        (Cover.card : ℝ) ^ 2 *
          ((4 * (max 1 (communicationMatrix R g).rank : ℝ)) ^ 2 *
            (A.card : ℝ) * (B.card : ℝ)) ^ BitString.sensitivity f := by
  classical
  let s := BitString.sensitivity f
  let r := max 1 (communicationMatrix R g).rank
  have hrpos : 1 ≤ r := le_max_left 1 _
  have hs_pos' : 0 < s := hs_pos
  have hXpos : 0 < Fintype.card X := Fintype.card_pos
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos
  have hXYpos : 0 < Fintype.card X * Fintype.card Y := Nat.mul_pos hXpos hYpos
  let countFalse : ℕ := (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = false).card
  let countTrue : ℕ := (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = true).card
  have hbadTrue : (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ true).card = countFalse :=
    congrArg Finset.card (Finset.ext fun ⟨x, y⟩ ↦ by cases g x y <;> simp)
  have hbadFalse : (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 ≠ false).card = countTrue :=
    congrArg Finset.card (Finset.ext fun ⟨x, y⟩ ↦ by cases g x y <;> simp)
  have hCover_pos : 1 ≤ Cover.card := by
    obtain ⟨rect, hrect, _⟩ := hcov (fun _ ↦ Classical.arbitrary X) (fun _ ↦ Classical.arbitrary Y)
    exact Finset.card_pos.mpr ⟨rect, hrect⟩
  -- Helper for the two biased cases.
  have hbiased_finish : ∀ (b : Bool) (A : Finset X) (B : Finset Y),
      A.Nonempty → B.Nonempty → (∀ x ∈ A, ∀ y ∈ B, g x y = b) →
      Fintype.card X < 2 * A.card → Fintype.card Y < 2 * B.card →
      ∃ A' : Finset X, ∃ B' : Finset Y, A'.Nonempty ∧ B'.Nonempty ∧ IsMonoFinRect g A' B' ∧
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s ≤
          (Cover.card : ℝ) ^ 2 *
            ((4 * (r : ℝ)) ^ 2 * (A'.card : ℝ) * (B'.card : ℝ)) ^ s := by
    intro b A B hAne hBne hABmono hAlarge hBlarge
    refine ⟨A, B, hAne, hBne, ⟨b, hABmono⟩, ?_⟩
    have h4AB : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤
        4 * (A.card : ℝ) * (B.card : ℝ) := by
      have hnat : Fintype.card X * Fintype.card Y ≤ 4 * A.card * B.card := by
        calc
          Fintype.card X * Fintype.card Y ≤ (2 * A.card) * (2 * B.card) :=
            Nat.mul_le_mul hAlarge.le hBlarge.le
          _ = 4 * A.card * B.card := by ring
      exact_mod_cast hnat
    have hpow_le : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s ≤
        ((4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) ^ s := by
      refine pow_le_pow_left₀ (by positivity) ?_ s
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrpos
      have h16 : (4 : ℝ) ≤ (4 * (r : ℝ)) ^ 2 := by nlinarith
      have hAB0 : (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by positivity
      calc
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ 4 * ((A.card : ℝ) * (B.card : ℝ)) := by
          linarith
        _ ≤ (4 * (r : ℝ)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h16 hAB0
        _ = (4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ) := by ring
    have hcov1 : (1 : ℝ) ≤ (Cover.card : ℝ) ^ 2 := by
      have hc : (1 : ℝ) ≤ (Cover.card : ℝ) := by exact_mod_cast hCover_pos
      nlinarith
    calc
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s
        = 1 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s := (one_mul _).symm
      _ ≤ (Cover.card : ℝ) ^ 2 * ((4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) ^ s :=
        mul_le_mul hcov1 hpow_le (by positivity) (by positivity)
  by_cases hbiasT : 4 * r * countFalse < Fintype.card X * Fintype.card Y
  · obtain ⟨A, B, hAne, hBne, hABmono, hAlarge, hBlarge⟩ :=
      gavinsky_lovett_biased_monoRect R g true (by rwa [hbadTrue])
    have ⟨A', B', h1, h2, h3, h4⟩ := hbiased_finish true A B hAne hBne hABmono hAlarge hBlarge
    exact ⟨A', B', h1, h2, h3, by simpa [s, r] using h4⟩
  · by_cases hbiasF : 4 * r * countTrue < Fintype.card X * Fintype.card Y
    · obtain ⟨A, B, hAne, hBne, hABmono, hAlarge, hBlarge⟩ :=
        gavinsky_lovett_biased_monoRect R g false (by rwa [hbadFalse])
      have ⟨A', B', h1, h2, h3, h4⟩ := hbiased_finish false A B hAne hBne hABmono hAlarge hBlarge
      exact ⟨A', B', h1, h2, h3, by simpa [s, r] using h4⟩
    · -- Balanced case: permute sensitive coordinates to `Fin s` and invoke `claim_subadditivity`.
      have hbal : ∀ b : Bool, Fintype.card X * Fintype.card Y ≤
          4 * r * (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card := by
        intro b
        cases b
        · exact not_lt.mp hbiasT
        · exact not_lt.mp hbiasF
      have hpos : ∀ b : Bool,
          0 < (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card := by
        intro b
        have hb := hbal b
        by_contra h0
        have hc0 : (Finset.univ.filter fun xy : X × Y ↦ g xy.1 xy.2 = b).card = 0 := by omega
        rw [hc0, mul_zero] at hb
        omega
      obtain ⟨z₀, _, hz₀_sens⟩ := Finset.exists_mem_eq_sup
        (Finset.univ : Finset (BitString n)) Finset.univ_nonempty (BitString.sensitivityAt f)
      let S : Finset (Fin n) := BitString.sensitiveCoords f z₀
      have hScard : S.card = s := hz₀_sens.symm
      have hsn : s ≤ n := BitString.sensitivity_le_card f
      -- Build a permutation `e : Fin n ≃ Fin n` sending `{k | k.val < s}` onto `S`.
      let Slt : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
      have hSlt_card : Slt.card = s := by
        let e0 : Fin s ≃ Slt :=
          { toFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hsn⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
            invFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl }
        rw [← Fintype.card_coe, ← Fintype.card_congr e0, Fintype.card_fin]
      have hSc_card : Sltᶜ.card = Sᶜ.card := by
        have h1 := Finset.card_add_card_compl Slt
        have h2 := Finset.card_add_card_compl S
        omega
      let eIn : Slt ≃ S := (Fintype.equivFinOfCardEq (n := s) (by simp [hSlt_card])).trans
        (Fintype.equivFinOfCardEq (n := s) (by simp [hScard])).symm
      let eOut : ↥Sltᶜ ≃ ↥Sᶜ :=
        (Fintype.equivFinOfCardEq (n := Sᶜ.card)
          ((Fintype.card_coe Sltᶜ).trans hSc_card)).trans
        (Fintype.equivFinOfCardEq (n := Sᶜ.card) (Fintype.card_coe Sᶜ)).symm
      let e : Fin n ≃ Fin n :=
        { toFun := fun i ↦ if hi : i ∈ Slt then (eIn ⟨i, hi⟩).1
            else (eOut ⟨i, Finset.mem_compl.mpr hi⟩).1
          invFun := fun j ↦ if hj : j ∈ S then (eIn.symm ⟨j, hj⟩).1
            else (eOut.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
          left_inv := fun i ↦ by
            dsimp only
            by_cases hi : i ∈ Slt
            · rw [dite_eq_left hi, dite_eq_left (eIn ⟨i, hi⟩).2]
              exact congrArg Subtype.val (eIn.symm_apply_apply ⟨i, hi⟩)
            · have hnot : (eOut ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ S :=
                Finset.mem_compl.mp (eOut ⟨i, Finset.mem_compl.mpr hi⟩).2
              rw [dite_eq_right hi, dite_eq_right hnot]
              exact congrArg Subtype.val (eOut.symm_apply_apply ⟨i, Finset.mem_compl.mpr hi⟩)
          right_inv := fun j ↦ by
            dsimp only
            by_cases hj : j ∈ S
            · rw [dite_eq_left hj, dite_eq_left (eIn.symm ⟨j, hj⟩).2]
              exact congrArg Subtype.val (eIn.apply_symm_apply ⟨j, hj⟩)
            · have hnot : (eOut.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ Slt :=
                Finset.mem_compl.mp (eOut.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
              rw [dite_eq_right hj, dite_eq_right hnot]
              exact congrArg Subtype.val (eOut.apply_symm_apply ⟨j, Finset.mem_compl.mpr hj⟩) }
      have he_lt : ∀ k : Fin s, e ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩ ∈ S := by
        intro k
        have hmem : (⟨k.val, lt_of_lt_of_le k.isLt hsn⟩ : Fin n) ∈ Slt :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
        simp only [e, Equiv.coe_fn_mk, dite_eq_left hmem]
        exact (eIn ⟨_, hmem⟩).2
      let f' : BooleanFunction n := fun w ↦ f (w ∘ e.symm)
      let z : BitString n := z₀ ∘ e
      have hf'_z : f' z = f z₀ := by
        dsimp [f', z]
        congr 1; funext j; simp
      have hf'_sens : ∀ k : Fin s,
          f' (Function.update z ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩
            (!(z ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩))) ≠ f' z := by
        intro k
        let kn : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩
        have hsens_e := BitString.mem_sensitiveCoords.mp (he_lt k)
        have hupd : (Function.update z kn (!(z kn))) ∘ e.symm =
            Function.update z₀ (e kn) (!(z₀ (e kn))) := by
          funext j
          by_cases hj : j = e kn
          · subst hj; simp [Function.update, z]
          · have hne : e.symm j ≠ kn := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
            simp [Function.update, hj, hne, z]
        rw [hf'_z]
        dsimp [f']
        rw [hupd]
        exact hsens_e
      -- Pull back the monochromatic cover along `e`.
      let pullRect : Finset (Fin n → X) × Finset (Fin n → Y) →
          Finset (Fin n → X) × Finset (Fin n → Y) := fun rect ↦
        (Finset.univ.filter fun u ↦ (u ∘ e.symm) ∈ rect.1,
         Finset.univ.filter fun v ↦ (v ∘ e.symm) ∈ rect.2)
      let Cover' := Cover.image pullRect
      have hCover'_le : Cover'.card ≤ Cover.card := Finset.card_image_le
      have hCover'_cov : ∀ u : Fin n → X, ∀ v : Fin n → Y,
          ∃ rect' ∈ Cover', u ∈ rect'.1 ∧ v ∈ rect'.2 := by
        intro u v
        obtain ⟨rect, hrect, hu, hv⟩ := hcov (u ∘ e.symm) (v ∘ e.symm)
        exact ⟨pullRect rect, Finset.mem_image_of_mem pullRect hrect,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      have hCover'_mono : ∀ rect' ∈ Cover', IsMonoFinRect (composeGadget f' g) rect'.1 rect'.2 := by
        intro rect' hrect'
        rcases Finset.mem_image.mp hrect' with ⟨rect, hrect, rfl⟩
        obtain ⟨c, hc⟩ := hmono rect hrect
        refine ⟨c, fun u hu v hv ↦ ?_⟩
        exact hc (u ∘ e.symm) (Finset.mem_filter.mp hu).2 (v ∘ e.symm) (Finset.mem_filter.mp hv).2
      -- Choose a heaviest rectangle `Rect` under `p := conditionedProdPMF g z hpos`.
      let p := conditionedProdPMF g z hpos
      let rectMass : Finset (Fin n → X) × Finset (Fin n → Y) → ℝ := fun rect ↦
        ∑ uv ∈ rect.1 ×ˢ rect.2, (p uv).toReal
      have hCover'_ne : Cover'.Nonempty := by
        obtain ⟨rect', hrect', _⟩ := hCover'_cov (fun _ ↦ Classical.arbitrary X)
          (fun _ ↦ Classical.arbitrary Y)
        exact ⟨rect', hrect'⟩
      obtain ⟨Rect, hRect_mem, hRect_max⟩ := Finset.exists_max_image Cover' rectMass hCover'_ne
      have h1_le_sum : (1 : ℝ) ≤ (Cover'.card : ℝ) * rectMass Rect := by
        have hsub : (Finset.univ : Finset ((Fin n → X) × (Fin n → Y))) ⊆
            Cover'.biUnion fun rect ↦ rect.1 ×ˢ rect.2 := by
          intro uv _
          obtain ⟨rect', hrect', hu, hv⟩ := hCover'_cov uv.1 uv.2
          exact Finset.mem_biUnion.mpr ⟨rect', hrect', Finset.mem_product.mpr ⟨hu, hv⟩⟩
        have hbi_le : ∀ S' : Finset (Finset (Fin n → X) × Finset (Fin n → Y)),
            (∑ uv ∈ S'.biUnion (fun rect ↦ rect.1 ×ˢ rect.2), (p uv).toReal) ≤
              ∑ rect ∈ S', ∑ uv ∈ rect.1 ×ˢ rect.2, (p uv).toReal := by
          intro S'
          induction S' using Finset.induction_on with
          | empty => simp
          | @insert rect S' hnot ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hnot]
            have hsplit := Finset.sum_union_inter (s₁ := rect.1 ×ˢ rect.2)
              (s₂ := S'.biUnion (fun r ↦ r.1 ×ˢ r.2)) (f := fun uv ↦ (p uv).toReal)
            have hinter : 0 ≤ ∑ uv ∈ rect.1 ×ˢ rect.2 ∩ S'.biUnion (fun r ↦ r.1 ×ˢ r.2),
                (p uv).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
            linarith
        calc
          (1 : ℝ) = ∑ uv : (Fin n → X) × (Fin n → Y), (p uv).toReal := (PMF.sum_toReal p).symm
          _ ≤ ∑ uv ∈ Cover'.biUnion (fun rect ↦ rect.1 ×ˢ rect.2), (p uv).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ ≤ ∑ rect ∈ Cover', ∑ uv ∈ rect.1 ×ˢ rect.2, (p uv).toReal := hbi_le Cover'
          _ ≤ ∑ _rect ∈ Cover', rectMass Rect :=
            Finset.sum_le_sum fun rect hrect ↦ hRect_max rect hrect
          _ = (Cover'.card : ℝ) * rectMass Rect := by rw [Finset.sum_const, nsmul_eq_mul]
      let T : ℝ := Real.logb 2 (Cover.card : ℝ)
      have hc_pos : (0 : ℝ) < (Cover.card : ℝ) := by exact_mod_cast hCover_pos
      have hRmass : (2 : ℝ) ^ (-T) ≤ rectMass Rect := by
        have h2T : (2 : ℝ) ^ (-T) = (Cover.card : ℝ)⁻¹ := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hc_pos]
        rw [h2T, inv_le_iff_one_le_mul₀' hc_pos]
        have hcs : (Cover'.card : ℝ) ≤ (Cover.card : ℝ) := by exact_mod_cast hCover'_le
        have hrm_nn : 0 ≤ rectMass Rect := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        exact h1_le_sum.trans (mul_le_mul_of_nonneg_right hcs hrm_nn)
      -- Apply `claim_subadditivity`.
      have hsubadd := claim_subadditivity R hsn g z hbal hpos Rect T hRmass
      let hmass : 0 < ∑ uv ∈ Rect.1 ×ˢ Rect.2, (p uv).toReal :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hRmass
      let pR := rectCondPMF p Rect hmass
      -- Average over `i : Fin s`.
      let targetSum : ℝ := (s : ℝ) * Real.logb 2
        (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (4 * (r : ℝ)) ^ 2) - 2 * T
      let termK : Fin s → ℝ := fun k ↦
        PMF.conditionalEntropy (pR.map fun uv ↦
          ((maskLt k.val uv.1, maskGe s uv.1, maskGt k.val uv.2),
            uv.1 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩)) +
        PMF.conditionalEntropy (pR.map fun uv ↦
          ((maskLt k.val uv.1, maskGe s uv.1, maskGt k.val uv.2),
            uv.2 ⟨k.val, lt_of_lt_of_le k.isLt hsn⟩))
      have hsum_ge : targetSum ≤ ∑ k : Fin s, termK k := by
        simpa [targetSum, termK, r, pR, hmass, p] using hsubadd
      obtain ⟨kOpt, hkOpt⟩ : ∃ k : Fin s, targetSum ≤ (s : ℝ) * termK k := by
        by_contra hno
        push Not at hno
        have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos'⟩, Finset.mem_univ _⟩
        have hsum_lt : (∑ k : Fin s, (s : ℝ) * termK k) < ∑ _k : Fin s, targetSum :=
          Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hno k
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_lt
        have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos'
        linarith [mul_le_mul_of_nonneg_left hsum_ge hs_r.le]
      -- Average over conditioning values `zOpt = (x_{<i}, x_{>s}, y_{>i})`.
      let kIdx : Fin n := ⟨kOpt.val, lt_of_lt_of_le kOpt.isLt hsn⟩
      let pUk := pR.map fun uv ↦ ((maskLt kOpt.val uv.1, maskGe s uv.1, maskGt kOpt.val uv.2),
        uv.1 kIdx)
      let pVk := pR.map fun uv ↦ ((maskLt kOpt.val uv.1, maskGe s uv.1, maskGt kOpt.val uv.2),
        uv.2 kIdx)
      have hfst_eq : pVk.map Prod.fst = pUk.map Prod.fst := by
        dsimp [pUk, pVk]
        rw [PMF.map_comp, PMF.map_comp]; rfl
      have hcomb_exp : termK kOpt = ∑ zOpt,
          ((pUk.map Prod.fst) zOpt).toReal *
            (PMF.entropy (PMF.conditionalSnd pUk zOpt) +
              PMF.entropy (PMF.conditionalSnd pVk zOpt)) := by
        change PMF.conditionalEntropy pUk + PMF.conditionalEntropy pVk = _
        rw [PMF.conditionalEntropy_eq_sum, PMF.conditionalEntropy_eq_sum, hfst_eq,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun zOpt _ ↦ by ring
      obtain ⟨zOpt, hzOpt_supp, hzOpt_ge⟩ :
          ∃ zOpt ∈ (pUk.map Prod.fst).support,
            termK kOpt ≤ PMF.entropy (PMF.conditionalSnd pUk zOpt) +
              PMF.entropy (PMF.conditionalSnd pVk zOpt) := by
        by_contra hno
        push Not at hno
        have hlt : (∑ zOpt, ((pUk.map Prod.fst) zOpt).toReal *
              (PMF.entropy (PMF.conditionalSnd pUk zOpt) +
                PMF.entropy (PMF.conditionalSnd pVk zOpt))) <
            ∑ zOpt, ((pUk.map Prod.fst) zOpt).toReal * termK kOpt := by
          obtain ⟨z₁, hz₁⟩ := (pUk.map Prod.fst).support_nonempty
          refine Finset.sum_lt_sum (fun zOpt _ ↦ ?_) ⟨z₁, Finset.mem_univ z₁, ?_⟩
          · by_cases hz : zOpt ∈ (pUk.map Prod.fst).support
            · exact mul_le_mul_of_nonneg_left (hno zOpt hz).le ENNReal.toReal_nonneg
            · rw [PMF.mem_support_iff, not_not] at hz; simp [hz]
          · exact mul_lt_mul_of_pos_left (hno z₁ hz₁)
              (ENNReal.toReal_pos hz₁ (PMF.apply_ne_top _ _))
        rw [← Finset.sum_mul, PMF.sum_toReal, one_mul, ← hcomb_exp] at hlt
        exact lt_irrefl _ hlt
      let qU := PMF.conditionalSnd pUk zOpt
      let qV := PMF.conditionalSnd pVk zOpt
      let A : Finset X := Finset.univ.filter fun a : X ↦ a ∈ qU.support
      let B : Finset Y := Finset.univ.filter fun b : Y ↦ b ∈ qV.support
      have hAne : A.Nonempty := by
        obtain ⟨a, ha⟩ := qU.support_nonempty
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      have hBne : B.Nonempty := by
        obtain ⟨b, hb⟩ := qV.support_nonempty
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
      have hHU_le : PMF.entropy qU ≤ Real.logb 2 (A.card : ℝ) :=
        PMF.entropy_le_logb_card_of_support_subset qU fun a ha ↦
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      have hHV_le : PMF.entropy qV ≤ Real.logb 2 (B.card : ℝ) :=
        PMF.entropy_le_logb_card_of_support_subset qV fun b hb ↦
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      -- Show `Rect` is colored by `f' z`.
      have hRect_fz : ∀ u ∈ Rect.1, ∀ v ∈ Rect.2, composeGadget f' g u v = f' z := by
        obtain ⟨c, hc⟩ := hCover'_mono Rect hRect_mem
        obtain ⟨⟨u₀, v₀⟩, huv₀⟩ := pR.support_nonempty
        have hmem₀ := (mem_support_rectCondPMF p Rect hmass).mp huv₀
        have hc_eq : c = f' z := by
          have h1 := hc u₀ hmem₀.1 v₀ hmem₀.2.1
          have h2 : composeGadget f' g u₀ v₀ = f' z := by
            rw [composeGadget_apply]
            congr 1; funext i
            exact conditionedProdPMF_support_eq g z hpos (u₀, v₀) hmem₀.2.2 i
          exact h1.symm.trans h2
        intro u hu v hv
        exact (hc u hu v hv).trans hc_eq
      -- Show `A × B` is monochromatic for `g` with color `z kIdx`.
      have hAB_mono : IsMonoFinRect g A B := by
        refine ⟨z kIdx, fun a ha b hb ↦ ?_⟩
        have haU : (zOpt, a) ∈ pUk.support :=
          (PMF.mem_support_conditionalSnd_iff pUk zOpt hzOpt_supp a).mp
            (Finset.mem_filter.mp ha).2
        have hbV : (zOpt, b) ∈ pVk.support :=
          (PMF.mem_support_conditionalSnd_iff pVk zOpt (hfst_eq ▸ hzOpt_supp) b).mp
            (Finset.mem_filter.mp hb).2
        obtain ⟨⟨u', v₁⟩, hu'R, hu'eq⟩ := (PMF.mem_support_map_iff _ _ _).mp haU
        obtain ⟨⟨u₁, v'⟩, hv'R, hv'eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hbV
        have hu'mem := (mem_support_rectCondPMF p Rect hmass).mp hu'R
        have hv'mem := (mem_support_rectCondPMF p Rect hmass).mp hv'R
        have ha_eq : u' kIdx = a := congrArg Prod.snd hu'eq
        have hb_eq : v' kIdx = b := congrArg Prod.snd hv'eq
        have hlt_eq : maskLt kOpt.val u' = maskLt kOpt.val u₁ :=
          (congrArg (fun t ↦ t.1.1) hu'eq).trans (congrArg (fun t ↦ t.1.1) hv'eq).symm
        have hgt_eq : maskGt kOpt.val v' = maskGt kOpt.val v₁ :=
          (congrArg (fun t ↦ t.1.2.2) hv'eq).trans (congrArg (fun t ↦ t.1.2.2) hu'eq).symm
        by_contra hne
        have hvec_flip : (fun i : Fin n ↦ g (u' i) (v' i)) =
            Function.update z kIdx (!(z kIdx)) := by
          funext i
          by_cases hik : i = kIdx
          · subst hik
            simp only [Function.update_self, ha_eq, hb_eq]
            cases hgab : g a b <;> cases hzk : z kIdx <;> simp_all
          · rw [Function.update_of_ne hik]
            have hne_val : i.val ≠ kOpt.val := fun h ↦ hik (Fin.ext h)
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have hu_i : u' i = u₁ i := by
                have hm := congrFun hlt_eq i
                simp only [maskLt, hlt, ↓reduceIte, Option.some.injEq] at hm
                exact hm
              rw [hu_i]
              exact conditionedProdPMF_support_eq g z hpos (u₁, v') hv'mem.2.2 i
            · have hv_i : v' i = v₁ i := by
                have hm := congrFun hgt_eq i
                simp only [maskGt, hgt, ↓reduceIte, Option.some.injEq] at hm
                exact hm
              rw [hv_i]
              exact conditionedProdPMF_support_eq g z hpos (u', v₁) hu'mem.2.2 i
        have hrect_ev : composeGadget f' g u' v' = f' z := hRect_fz u' hu'mem.1 v' hv'mem.2.1
        rw [composeGadget_apply] at hrect_ev
        rw [hvec_flip] at hrect_ev
        exact hf'_sens kOpt hrect_ev
      -- Convert the base-2 entropy inequality into the multiplicative size bound.
      refine ⟨A, B, hAne, hBne, hAB_mono, ?_⟩
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
      have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
      have hX_r : (0 : ℝ) < Fintype.card X := by exact_mod_cast hXpos
      have hY_r : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hYpos
      have h4r : (0 : ℝ) < 4 * (r : ℝ) := by positivity
      have hlog_ineq : targetSum ≤
          (s : ℝ) * (Real.logb 2 (A.card : ℝ) + Real.logb 2 (B.card : ℝ)) :=
        hkOpt.trans (mul_le_mul_of_nonneg_left (hzOpt_ge.trans (add_le_add hHU_le hHV_le))
          (Nat.cast_nonneg s))
      have hLpos : (0 : ℝ) < ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s :=
        pow_pos (mul_pos hX_r hY_r) s
      have hRpos : (0 : ℝ) < (Cover.card : ℝ) ^ 2 *
          ((4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) ^ s :=
        mul_pos (pow_pos hc_pos 2) (pow_pos (mul_pos (mul_pos (pow_pos h4r 2) hA_pos) hB_pos) s)
      have hlog_final :
          Real.logb 2 (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s) ≤
            Real.logb 2 ((Cover.card : ℝ) ^ 2 *
              ((4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) ^ s) := by
        have hLHS : Real.logb 2 (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s) =
            (s : ℝ) * Real.logb 2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
          Real.logb_pow 2 _ s
        have hRHS : Real.logb 2 ((Cover.card : ℝ) ^ 2 *
              ((4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) ^ s) =
            2 * Real.logb 2 (Cover.card : ℝ) +
              (s : ℝ) * (Real.logb 2 ((4 * (r : ℝ)) ^ 2) +
                Real.logb 2 (A.card : ℝ) + Real.logb 2 (B.card : ℝ)) := by
          rw [Real.logb_mul (pow_pos hc_pos 2).ne'
              (pow_pos (mul_pos (mul_pos (pow_pos h4r 2) hA_pos) hB_pos) s).ne',
            Real.logb_pow, Real.logb_pow,
            Real.logb_mul (mul_pos (pow_pos h4r 2) hA_pos).ne' hB_pos.ne',
            Real.logb_mul (pow_pos h4r 2).ne' hA_pos.ne']
          push_cast
          ring
        have hdiv : Real.logb 2 (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) /
            (4 * (r : ℝ)) ^ 2) =
            Real.logb 2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) -
              Real.logb 2 ((4 * (r : ℝ)) ^ 2) :=
          Real.logb_div (mul_pos hX_r hY_r).ne' (pow_pos h4r 2).ne'
        dsimp [targetSum, T] at hlog_ineq
        rw [hdiv] at hlog_ineq
        rw [hLHS, hRHS]
        linarith
      have hfinal := (Real.logb_le_logb (b := 2) (by norm_num) hLpos hRpos).mp hlog_final
      have hrcast : (r : ℝ) = max 1 ((communicationMatrix R g).rank : ℝ) := by simp [r]
      rw [hrcast] at hfinal
      exact hfinal

/-- **Lemma 1 (`lem:dense-rectangle`)** (`arXiv:2503.24351`, Section 1 & Section 3):
if `f ∘ g` can be covered by at most `2 ^ T` monochromatic rectangles, then `g` contains a
monochromatic rectangle `A × B` of density at least `2 ^ (-2T / s(f)) · (4 · rk_R(g)) ^ (-2)`
over any field `R`. -/
theorem dense_monochromatic_rectangle (R : Type*) [Field R] {n : ℕ} (f : BooleanFunction n)
    (hs_pos : 1 ≤ BitString.sensitivity f) {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (g : X → Y → Bool)
    (hr_pos : 1 ≤ (communicationMatrix R g).rank)
    (T : ℝ) (Cover : Finset (Finset (Fin n → X) × Finset (Fin n → Y)))
    (hCover_le : (Cover.card : ℝ) ≤ (2 : ℝ) ^ T)
    (hcov : ∀ x : Fin n → X, ∀ y : Fin n → Y, ∃ rect ∈ Cover, x ∈ rect.1 ∧ y ∈ rect.2)
    (hmono : ∀ rect ∈ Cover, IsMonoFinRect (composeGadget f g) rect.1 rect.2) :
    ∃ A : Finset X, ∃ B : Finset Y,
      A.Nonempty ∧ B.Nonempty ∧
      IsMonoFinRect g A B ∧
      (2 : ℝ) ^ (-(2 * T / (BitString.sensitivity f : ℝ))) *
          (4 * ((communicationMatrix R g).rank : ℝ)) ^ (-2 : ℤ) ≤
        ((A.card : ℝ) * (B.card : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  obtain ⟨A, B, hAne, hBne, hABmono, hmul⟩ :=
    dense_monochromatic_rectangle_mul R f hs_pos g Cover hcov hmono
  refine ⟨A, B, hAne, hBne, hABmono, ?_⟩
  let s := BitString.sensitivity f
  let r := (communicationMatrix R g).rank
  have hs_pos' : 0 < s := hs_pos
  have hrmax : max 1 r = r := max_eq_right hr_pos
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have h4r : (0 : ℝ) < 4 * (r : ℝ) := by positivity
  have hCov2 : (Cover.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 * T / (s : ℝ))) ^ s := by
    have h1 : (Cover.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ T) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hCover_le 2
    have h2 : ((2 : ℝ) ^ T) ^ 2 = ((2 : ℝ) ^ (2 * T / (s : ℝ))) ^ s := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ T) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (2 * T / (s : ℝ))) s, ← Real.rpow_mul (by norm_num)]
      have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos'.ne'
      congr 1
      push_cast
      field_simp [hs_ne]
    exact h1.trans_eq h2
  have hrmax_cast : (max 1 ((communicationMatrix R g).rank : ℝ)) = (r : ℝ) := by
    have : max 1 (communicationMatrix R g).rank = r := hrmax
    exact_mod_cast this
  change ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s ≤
      (Cover.card : ℝ) ^ 2 *
        ((4 * max 1 ((communicationMatrix R g).rank : ℝ)) ^ 2 *
          (A.card : ℝ) * (B.card : ℝ)) ^ s at hmul
  rw [hrmax_cast] at hmul
  have hpow : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s ≤
      ((2 : ℝ) ^ (2 * T / (s : ℝ)) *
        ((4 * (r : ℝ)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)))) ^ s := by
    calc
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ s
        ≤ (Cover.card : ℝ) ^ 2 *
            ((4 * (r : ℝ)) ^ 2 * (A.card : ℝ) * (B.card : ℝ)) ^ s := hmul
      _ ≤ ((2 : ℝ) ^ (2 * T / (s : ℝ))) ^ s *
            ((4 * (r : ℝ)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ))) ^ s := by
          rw [mul_assoc ((4 * (r : ℝ)) ^ 2)]
          exact mul_le_mul_of_nonneg_right hCov2 (by positivity)
      _ = ((2 : ℝ) ^ (2 * T / (s : ℝ)) *
            ((4 * (r : ℝ)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)))) ^ s := (mul_pow _ _ s).symm
  have hbase := le_of_pow_le_pow_left₀ hs_pos'.ne' (by positivity) hpow
  rw [le_div_iff₀ (mul_pos hXpos hYpos), zpow_neg, zpow_two, Real.rpow_neg (by norm_num)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * T / (s : ℝ)) := by positivity
  calc
    ((2 : ℝ) ^ (2 * T / (s : ℝ)))⁻¹ * ((4 * (r : ℝ)) * (4 * (r : ℝ)))⁻¹ *
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
      ≤ ((2 : ℝ) ^ (2 * T / (s : ℝ)))⁻¹ * ((4 * (r : ℝ)) * (4 * (r : ℝ)))⁻¹ *
          ((2 : ℝ) ^ (2 * T / (s : ℝ)) * ((4 * (r : ℝ)) ^ 2 * ((A.card : ℝ) * (B.card : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (A.card : ℝ) * (B.card : ℝ) := by
        field_simp [h2pos.ne', h4r.ne']

end Papers.arxiv_2503_24351

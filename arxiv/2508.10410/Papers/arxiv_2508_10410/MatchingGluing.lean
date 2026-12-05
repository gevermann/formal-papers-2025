module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.KnotTheory.PDCode.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Gluing of Perfect Matchings and Loop Counting

Computable walk-tracing gluing `glueMatching` and closed-loop counting `glueLoopCount` for gluing a
perfect matching on `α ⊕ γ` along a fixed-point-free involution on `γ`, together with congruence,
associativity, disjoint-union additivity, and the fixed-point-free involution product orbit count.

## Main declarations

* `Papers.arxiv_2508_10410.glueMatching`: induced perfect matching on `α`.
* `Papers.arxiv_2508_10410.glueLoopCount`: number of closed internal loops inside `γ`.
* `Papers.arxiv_2508_10410.congrPM`, `Papers.arxiv_2508_10410.sumPerfectMatching`: transport
  and disjoint sum of perfect matchings.
* `Papers.arxiv_2508_10410.orbitCount_involutive_mul_div_two`: orbit count of a product of two
  fixed-point-free involutions expressed via `glueLoopCount`.

## Source correspondence

* Supporting combinatorial infrastructure for `main.tex`
  (`\label{sec:tangle framework}`, Definition 4.1, and Lemma 4.5).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

section Gluing

/-- Given a perfect matching `E` on `α ⊕ γ` (`γ` finite) and a fixed-point-free involution `I` on
`γ`, trace the walk starting at `.inl x` alternating `E.val` and `Perm.sumCongr 1 I` until it
first returns to `α`. -/
def walkStep {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) :
    Perm (α ⊕ γ) :=
  E.val * Perm.sumCongr 1 I

/-- Computable single-step transition of the gluing walk on `α ⊕ γ` using a function `I : γ → γ`. -/
def walkStepFun {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) :
    α ⊕ γ → α ⊕ γ
  | .inl x => E.val (.inl x)
  | .inr c => E.val (.inr (I c))

theorem walkStepFun_inl {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) (x : α) :
    walkStepFun E I (.inl x) = E.val (.inl x) := rfl

theorem walkStepFun_inr {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) (c : γ) :
    walkStepFun E I (.inr c) = E.val (.inr (I c)) := rfl

theorem walkStepFun_eq_walkStep {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (z : α ⊕ γ) : walkStepFun E I z = walkStep E I z := by
  rcases z with x | c <;> rfl

private theorem walkStep_apply_inl {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (x : α) : walkStep E I (.inl x) = E.val (.inl x) := rfl

private theorem walkStep_apply_inr {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (c : γ) : walkStep E I (.inr c) = E.val (.inr (I c)) := rfl

private theorem perm_pow_comm {α : Type*} (g : Perm α) (m n : ℕ) (z : α) :
    (g ^ m) ((g ^ n) z) = (g ^ n) ((g ^ m) z) := by
  rw [← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply]

theorem walkStep_symm_orbit {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (hI : ∀ c, I (I c) = c) (k : ℕ) (z : α ⊕ γ) :
    (walkStep E I ^ k) (Perm.sumCongr 1 I ((walkStep E I ^ k) z)) = Perm.sumCongr 1 I z := by
  have hII : ∀ w : α ⊕ γ,
      Perm.sumCongr (1 : Perm α) I (Perm.sumCongr (1 : Perm α) I w) = w :=
    fun w ↦ by rcases w with a | g <;> simp [hI]
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
      have h2 : (walkStep E I ^ (k + 1)) (Perm.sumCongr 1 I ((walkStep E I ^ (k + 1)) z)) =
          walkStep E I ((walkStep E I ^ k)
            (Perm.sumCongr 1 I ((walkStep E I ^ k) (walkStep E I z)))) := by
        conv_lhs =>
          rw [pow_succ', Perm.mul_apply]
          arg 2; arg 2; rw [← pow_mul_comm', Perm.mul_apply]
      rw [h2, ih (walkStep E I z)]
      calc
        walkStep E I (Perm.sumCongr 1 I (walkStep E I z))
          = E.val (Perm.sumCongr 1 I (Perm.sumCongr 1 I (E.val (Perm.sumCongr 1 I z)))) := rfl
        _ = E.val (E.val (Perm.sumCongr 1 I z)) := by rw [hII]
        _ = Perm.sumCongr 1 I z := E.apply_apply _

theorem exists_walk_isLeft {α γ : Type*} [Fintype γ] (E : PerfectMatching (α ⊕ γ))
    (I : Perm γ) (hI : ∀ c, I (I c) = c) (x : α) :
    ∃ k ≤ Fintype.card γ, ((walkStep E I ^ (k + 1)) (.inl x)).isLeft := by
  by_contra hall
  push Not at hall
  have hright : ∀ k ≤ Fintype.card γ, ∃ c : γ, (walkStep E I ^ (k + 1)) (.inl x) = .inr c := by
    intro k hk
    have h := hall k hk
    cases hz : (walkStep E I ^ (k + 1)) (.inl x) with
    | inl y => simp [hz] at h
    | inr c => exact ⟨c, rfl⟩
  choose f hf using hright
  have hinj : ∀ (a : ℕ) (ha : a ≤ Fintype.card γ) (b : ℕ) (hb : b ≤ Fintype.card γ),
      f a ha = f b hb → a = b := by
    intro a ha b hb hab
    wlog hle : a ≤ b generalizing a b
    · exact (this b hb a ha hab.symm (by omega)).symm
    have heq : (walkStep E I ^ (a + 1)) (.inl x) = (walkStep E I ^ (b + 1)) (.inl x) := by
      rw [hf a ha, hf b hb, hab]
    have hback : (walkStep E I ^ (b - a)) (.inl x) = .inl x := by
      have h1 := walkStep_symm_orbit E I hI (a + 1) (.inl x)
      have hb1 := walkStep_symm_orbit E I hI (b + 1) (.inl x)
      have hsum : Perm.sumCongr (1 : Perm α) I (.inl x) = .inl x := rfl
      rw [hsum] at h1 hb1
      rw [← heq, show b + 1 = (b - a) + (a + 1) by omega, pow_add, Perm.mul_apply] at hb1
      have h2 := congrArg (walkStep E I ^ (b - a)) h1
      exact h2.symm.trans hb1
    by_contra hne
    have hpos : 1 ≤ b - a := by omega
    have hlt : b - a - 1 ≤ Fintype.card γ := by omega
    have hsub : b - a - 1 + 1 = b - a := by omega
    have hr := hf (b - a - 1) hlt
    rw [hsub, hback] at hr
    cases hr
  let g : Fin (Fintype.card γ + 1) → γ := fun i ↦ f i.val (Nat.lt_succ_iff.mp i.isLt)
  have hginj : Function.Injective g := fun i j hij ↦
    Fin.ext (hinj i.val (Nat.lt_succ_iff.mp i.isLt) j.val (Nat.lt_succ_iff.mp j.isLt) hij)
  have hcard := Fintype.card_le_of_injective g hginj
  simp at hcard

/-- Fuel-bounded recursive walk tracer returning the first `α` endpoint reached within `n` steps
(or fallback `x₀`). -/
def traceWalk {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) (x₀ : α) :
    ℕ → α ⊕ γ → α
  | 0, _ => x₀
  | k + 1, z =>
      match walkStepFun E I z with
      | .inl y => y
      | .inr c => traceWalk E I x₀ k (.inr c)

theorem traceWalk_zero {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ)
    (x₀ : α) (z : α ⊕ γ) : traceWalk E I x₀ 0 z = x₀ := rfl

theorem traceWalk_succ {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ)
    (x₀ : α) (k : ℕ) (z : α ⊕ γ) :
    traceWalk E I x₀ (k + 1) z =
      match walkStepFun E I z with
      | .inl y => y
      | .inr c => traceWalk E I x₀ k (.inr c) := rfl

theorem traceWalk_eq_of_isLeft {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (x₀ : α) : ∀ (n m : ℕ) (z : α ⊕ γ) (y : α),
    m < n →
    (∀ j < m, ((walkStep E I ^ (j + 1)) z).isRight) →
    (walkStep E I ^ (m + 1)) z = .inl y →
    traceWalk E I x₀ n z = y
  | 0, _, _, _, hm, _, _ => by omega
  | n + 1, 0, z, y, _, _, hhit => by
      simp only [zero_add, pow_one] at hhit
      simp [traceWalk, walkStepFun_eq_walkStep, hhit]
  | n + 1, m + 1, z, y, hm, hright, hhit => by
      have hr0 := hright 0 (Nat.zero_lt_succ m)
      simp only [zero_add, pow_one] at hr0
      cases hz1 : walkStep E I z with
      | inl w => simp [hz1] at hr0
      | inr c =>
          simp only [traceWalk, walkStepFun_eq_walkStep, hz1]
          refine traceWalk_eq_of_isLeft E I x₀ n m (.inr c) y (by omega) (fun j hj ↦ ?_) ?_
          · have h1 := hright (j + 1) (by omega)
            rw [pow_succ, Perm.mul_apply, hz1] at h1
            exact h1
          · rw [pow_succ, Perm.mul_apply, hz1] at hhit
            exact hhit

/-- Underlying boundary pairing function on `α` induced by gluing `E` along `I`. -/
def glueFn {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) (x : α) : α :=
  traceWalk E I x (Fintype.card γ + 1) (.inl x)

theorem glueFn_def {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) (x : α) :
    glueFn E I x = traceWalk E I x (Fintype.card γ + 1) (.inl x) := rfl

/-- Glue a perfect matching `E` on `α ⊕ γ` (`γ` finite) along a fixed-point-free involution `I` on
`γ`, yielding the induced perfect matching on `α` (computable via bounded walk tracing). -/
def glueMatching {α γ : Type*} [Fintype γ] (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c) : PerfectMatching α :=
  let hit : α → ℕ := fun x ↦ Nat.find (exists_walk_isLeft E I hI x)
  let fnSpec : α → α := fun x ↦
    match (walkStep E I ^ (hit x + 1)) (.inl x) with
    | .inl y => y
    | .inr _ => x
  have hfnSpec_eq : ∀ x, (walkStep E I ^ (hit x + 1)) (.inl x) = .inl (fnSpec x) := by
    intro x
    have hspec := (Nat.find_spec (exists_walk_isLeft E I hI x)).2
    dsimp only [fnSpec]
    match h : (walkStep E I ^ (hit x + 1)) (.inl x) with
    | .inl y => rfl
    | .inr c => rw [h] at hspec; cases hspec
  have hmin : ∀ x m, m < hit x → ((walkStep E I ^ (m + 1)) (.inl x)).isRight := by
    intro x m hm
    have hnot := Nat.find_min (exists_walk_isLeft E I hI x) hm
    push Not at hnot
    have h2 := hnot (le_trans (Nat.le_of_lt hm) (Nat.find_spec (exists_walk_isLeft E I hI x)).1)
    cases hz : (walkStep E I ^ (m + 1)) (.inl x) with
    | inl y => simp [hz] at h2
    | inr c => rfl
  have hfn_eq_spec : ∀ x, glueFn E I x = fnSpec x := by
    intro x
    have hle : hit x ≤ Fintype.card γ := (Nat.find_spec (exists_walk_isLeft E I hI x)).1
    exact traceWalk_eq_of_isLeft E I x (Fintype.card γ + 1) (hit x) (.inl x) (fnSpec x)
      (by omega) (hmin x) (hfnSpec_eq x)
  have hinv_spec : ∀ x, fnSpec (fnSpec x) = x := by
    intro x
    have hback : (walkStep E I ^ (hit x + 1)) (.inl (fnSpec x)) = .inl x := by
      have h1 := walkStep_symm_orbit E I hI (hit x + 1) (.inl x)
      rw [hfnSpec_eq x] at h1
      simpa [Perm.sumCongr_apply] using h1
    have hle : hit (fnSpec x) ≤ hit x :=
      Nat.find_min' (exists_walk_isLeft E I hI (fnSpec x))
        ⟨(Nat.find_spec (exists_walk_isLeft E I hI x)).1, by rw [hback]; rfl⟩
    have hge : hit x ≤ hit (fnSpec x) := by
      by_contra hlt
      push Not at hlt
      let j := hit (fnSpec x) + 1
      let k := hit x + 1 - j
      have hkj : k + j = hit x + 1 := by omega
      have hk_pos : 1 ≤ k := by omega
      have hk_lt : k - 1 < hit x := by omega
      have hm := hmin x (k - 1) hk_lt
      rw [show k - 1 + 1 = k by omega] at hm
      cases hz : (walkStep E I ^ k) (.inl x) with
      | inl y => simp [hz] at hm
      | inr c =>
          have hsym := walkStep_symm_orbit E I hI k (.inl x)
          rw [hz] at hsym
          simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, Perm.one_apply] at hsym
          have hback2 : (walkStep E I ^ k) ((walkStep E I ^ j) (.inl (fnSpec x))) = .inl x := by
            rw [← Perm.mul_apply, ← pow_add, hkj]
            exact hback
          have hj_eq : (walkStep E I ^ j) (.inl (fnSpec x)) = .inr (I c) :=
            (walkStep E I ^ k).injective (hback2.trans hsym.symm)
          have hhit_fn := hfnSpec_eq (fnSpec x)
          change (walkStep E I ^ j) (.inl (fnSpec x)) = .inl (fnSpec (fnSpec x)) at hhit_fn
          rw [hj_eq] at hhit_fn
          cases hhit_fn
    have heq_hit : hit (fnSpec x) = hit x := Nat.le_antisymm hle hge
    have hfin : (walkStep E I ^ (hit (fnSpec x) + 1)) (.inl (fnSpec x)) = .inl x := by
      rw [heq_hit]; exact hback
    rw [hfnSpec_eq (fnSpec x)] at hfin
    exact Sum.inl.inj hfin
  have hne_spec : ∀ x, fnSpec x ≠ x := by
    intro x hxeq
    have h1 := hfnSpec_eq x
    rw [hxeq] at h1
    rcases Nat.even_or_odd (hit x + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq_pos : 1 ≤ q := by omega
      have hsplit : (walkStep E I ^ q) ((walkStep E I ^ q) (.inl x)) = .inl x := by
        rw [← Perm.mul_apply, ← pow_add, show q + q = hit x + 1 by omega]
        exact h1
      have hsym := walkStep_symm_orbit E I hI q (.inl x)
      have hsum : Perm.sumCongr (1 : Perm α) I (.inl x) = .inl x := rfl
      rw [hsum] at hsym
      have heq_mid : Perm.sumCongr (1 : Perm α) I ((walkStep E I ^ q) (.inl x)) =
          (walkStep E I ^ q) (.inl x) :=
        (walkStep E I ^ q).injective (hsym.trans hsplit.symm)
      have hm := hmin x (q - 1) (by omega)
      rw [show q - 1 + 1 = q by omega] at hm
      cases hz : (walkStep E I ^ q) (.inl x) with
      | inl y => simp [hz] at hm
      | inr c =>
          rw [hz] at heq_mid
          exact hIne c (Sum.inr.inj heq_mid)
    · have hsplit : (walkStep E I ^ q) (walkStep E I ((walkStep E I ^ q) (.inl x))) = .inl x := by
        calc
          (walkStep E I ^ q) (walkStep E I ((walkStep E I ^ q) (.inl x)))
            = (walkStep E I ^ q * (walkStep E I * walkStep E I ^ q)) (.inl x) := rfl
          _ = (walkStep E I ^ q * (walkStep E I ^ q * walkStep E I)) (.inl x) := by
              rw [pow_mul_comm']
          _ = (walkStep E I ^ (q + (q + 1))) (.inl x) := by
              rw [← pow_succ, ← pow_add]
          _ = .inl x := by
              rw [show q + (q + 1) = hit x + 1 by omega]
              exact h1
      have hsym := walkStep_symm_orbit E I hI q (.inl x)
      have hsum : Perm.sumCongr (1 : Perm α) I (.inl x) = .inl x := rfl
      rw [hsum] at hsym
      have heq_mid : walkStep E I ((walkStep E I ^ q) (.inl x)) =
          Perm.sumCongr (1 : Perm α) I ((walkStep E I ^ q) (.inl x)) :=
        (walkStep E I ^ q).injective (hsplit.trans hsym.symm)
      exact E.apply_ne _ heq_mid
  have hinv : ∀ x, glueFn E I (glueFn E I x) = x := fun x ↦ by
    rw [hfn_eq_spec, hfn_eq_spec, hinv_spec]
  have hne : ∀ x, glueFn E I x ≠ x := fun x ↦ by rw [hfn_eq_spec]; exact hne_spec x
  ⟨{ toFun := glueFn E I
     invFun := glueFn E I
     left_inv := hinv
     right_inv := hinv },
   isPerfectMatching_iff.mpr ⟨hinv, hne⟩⟩

theorem glueMatching_apply {α γ : Type*} [Fintype γ] (E : PerfectMatching (α ⊕ γ))
    (I : Perm γ) (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c) (x : α) :
    (glueMatching E I hI hIne).val x = glueFn E I x := rfl

/-- `k`-fold iteration of `walkStepFun E I` on `α ⊕ γ`. -/
def walkPow {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) :
    ℕ → α ⊕ γ → α ⊕ γ
  | 0, z => z
  | k + 1, z => walkStepFun E I (walkPow E I k z)

/-- Boolean test checking whether `.inr c` remains in `γ` for `Fintype.card γ + 1` steps and
has minimal `rank` among all `γ`-vertices visited along its forward walk. -/
def isMinOrbitRep {α γ : Type*} [Fintype γ] (rank : γ → ℕ)
    (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) (c : γ) : Bool :=
  (List.finRange (Fintype.card γ + 1)).all fun k ↦
    (walkPow E I (k.val + 1) (.inr c)).isRight &&
      match walkPow E I k.val (.inr c) with
      | .inl _ => true
      | .inr c' => decide (rank c ≤ rank c')

/-- Count closed internal circles inside `γ` when gluing a perfect matching `E` on `α ⊕ γ` along
a fixed-point-free involution `I` on `γ` (with injective ranking `rank : γ → ℕ`): half the number of
rank-minimal orbit representatives `c : γ` whose `walkStep E I` orbit never exits into `α`. -/
def glueLoopCount {α γ : Type*} [Fintype γ] (rank : γ → ℕ)
    (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) : ℕ :=
  (Finset.univ.filter fun c : γ ↦ isMinOrbitRep rank E I c = true).card / 2

theorem glueLoopCount_def {α γ : Type*} [Fintype γ] (rank : γ → ℕ)
    (E : PerfectMatching (α ⊕ γ)) (I : γ → γ) :
    glueLoopCount rank E I =
      (Finset.univ.filter fun c : γ ↦ isMinOrbitRep rank E I c = true).card / 2 := rfl

private theorem walkPow_eq_walkStep_pow {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) :
    ∀ (k : ℕ) (z : α ⊕ γ), walkPow E I k z = (walkStep E I ^ k) z
  | 0, _ => rfl
  | k + 1, z => by
      simp only [walkPow, walkStepFun_eq_walkStep, walkPow_eq_walkStep_pow E I k z]
      rw [pow_succ', Perm.mul_apply]

/-- One-step adjacency relation on `α ⊕ γ` generated by the internal involution `I` on `γ`
and the matching involution `E.val`. -/
abbrev GlueRel {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (z₁ z₂ : α ⊕ γ) : Prop :=
  z₂ = Perm.sumCongr (1 : Perm α) I z₁ ∨ z₂ = E.val z₁

theorem eqvGen_glueRel_iff {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (hI : ∀ c, I (I c) = c) (z₁ z₂ : α ⊕ γ) :
    Relation.EqvGen (GlueRel E I) z₁ z₂ ↔
      (walkStep E I).SameCycle z₁ z₂ ∨
        (walkStep E I).SameCycle (Perm.sumCongr (1 : Perm α) I z₁) z₂ := by
  have hg : Function.Involutive (Perm.sumCongr (1 : Perm α) I) := fun z ↦ by
    rcases z with a | c <;> simp [hI]
  exact E.prop.involutive.eqvGen_iff_sameCycle hg

theorem eqvGen_glueRel_inl_iff {α γ : Type*} (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (hI : ∀ c, I (I c) = c) (x : α) (z : α ⊕ γ) :
    Relation.EqvGen (GlueRel E I) (.inl x) z ↔ (walkStep E I).SameCycle (.inl x) z := by
  rw [eqvGen_glueRel_iff E I hI]
  have hsum : Perm.sumCongr (1 : Perm α) I (.inl x) = .inl x := rfl
  rw [hsum, or_self]

private theorem walkStep_hit_eq_glueMatching {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c)
    (x : α) :
    (walkStep E I ^ (Nat.find (exists_walk_isLeft E I hI x) + 1)) (.inl x) =
      .inl ((glueMatching E I hI hIne).val x) := by
  let hit := Nat.find (exists_walk_isLeft E I hI x)
  have hspec := (Nat.find_spec (exists_walk_isLeft E I hI x)).2
  have hmin : ∀ k < hit, ((walkStep E I ^ (k + 1)) (.inl x)).isRight := by
    intro k hk
    have hnot := Nat.find_min (exists_walk_isLeft E I hI x) hk
    push Not at hnot
    have h2 := hnot (le_trans (Nat.le_of_lt hk) (Nat.find_spec (exists_walk_isLeft E I hI x)).1)
    cases hz : (walkStep E I ^ (k + 1)) (.inl x) with
    | inl w => simp [hz] at h2
    | inr c => rfl
  cases hz : (walkStep E I ^ (hit + 1)) (.inl x) with
  | inr c => rw [hz] at hspec; cases hspec
  | inl w =>
      have htr := traceWalk_eq_of_isLeft E I x (Fintype.card γ + 1) hit (.inl x) w
        (Nat.lt_succ_of_le (Nat.find_spec (exists_walk_isLeft E I hI x)).1) hmin hz
      have hval : (glueMatching E I hI hIne).val x = w := htr
      rw [hval]

private theorem walkStep_pow_inl_eq_inl_iff {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c) :
    ∀ (n : ℕ) (x y : α),
      (walkStep E I ^ n) (.inl x) = .inl y → y = x ∨ y = (glueMatching E I hI hIne).val x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro x y hn
      cases n with
      | zero =>
          simp only [pow_zero, Perm.coe_one, id_eq, Sum.inl.injEq] at hn
          exact Or.inl hn.symm
      | succ m =>
          let hit := Nat.find (exists_walk_isLeft E I hI x)
          have hle : hit ≤ m := by
            by_contra hgt
            push Not at hgt
            have hnot := Nat.find_min (exists_walk_isLeft E I hI x) hgt
            push Not at hnot
            have h2 := hnot (le_trans (Nat.le_of_lt hgt)
              (Nat.find_spec (exists_walk_isLeft E I hI x)).1)
            rw [hn] at h2
            simp at h2
          let y₁ := (glueMatching E I hI hIne).val x
          have hrem : (walkStep E I ^ (m - hit)) (.inl y₁) = .inl y := by
            rw [← walkStep_hit_eq_glueMatching E I hI hIne x, ← Perm.mul_apply, ← pow_add,
              show m - hit + (hit + 1) = m + 1 by omega]
            exact hn
          rcases ih (m - hit) (by omega) y₁ y hrem with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl ((glueMatching E I hI hIne).apply_apply x)

theorem eqvGen_glueRel_inl_inl_iff {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c)
    (x y : α) :
    Relation.EqvGen (GlueRel E I) (.inl x) (.inl y) ↔
      y = x ∨ y = (glueMatching E I hI hIne).val x := by
  rw [eqvGen_glueRel_inl_iff E I hI]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | ofNat n =>
        exact walkStep_pow_inl_eq_inl_iff E I hI hIne n x y hk
    | negSucc n =>
        rw [zpow_negSucc, Perm.inv_eq_iff_eq] at hk
        rcases walkStep_pow_inl_eq_inl_iff E I hI hIne (n + 1) y x hk.symm with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr (by rw [hxy, (glueMatching E I hI hIne).apply_apply])
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨(Nat.find (exists_walk_isLeft E I hI x) + 1 : ℕ),
        walkStep_hit_eq_glueMatching E I hI hIne x⟩

private theorem walkStep_pow_period_inr_of_bounded {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (c : γ)
    (hb : ∀ k ≤ Fintype.card γ, ((walkStep E I ^ (k + 1)) (.inr c)).isRight) :
    ∃ p ≥ 1, p ≤ Fintype.card γ ∧ (walkStep E I ^ p) (.inr c) = .inr c := by
  have hright : ∀ k ≤ Fintype.card γ, ∃ d : γ, (walkStep E I ^ (k + 1)) (.inr c) = .inr d := by
    intro k hk
    have h := hb k hk
    cases hz : (walkStep E I ^ (k + 1)) (.inr c) with
    | inl x => simp [hz] at h
    | inr d => exact ⟨d, rfl⟩
  choose f hf using hright
  let g : Fin (Fintype.card γ + 1) → γ := fun i ↦ f i.val (Nat.lt_succ_iff.mp i.isLt)
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hc := Fintype.card_le_of_injective g hinj
    simp at hc
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  have heq : (walkStep E I ^ (i.val + 1)) (.inr c) = (walkStep E I ^ (j.val + 1)) (.inr c) := by
    rw [hf i.val (Nat.lt_succ_iff.mp i.isLt), hf j.val (Nat.lt_succ_iff.mp j.isLt)]
    exact congrArg Sum.inr hij
  refine ⟨j.val - i.val, by omega, by have := j.isLt; omega, ?_⟩
  apply (walkStep E I ^ (i.val + 1)).injective
  rw [← Perm.mul_apply, ← pow_add, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
  exact heq.symm

private theorem walkStep_inr_closed_of_bounded {α γ : Type*} [Fintype γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (c : γ)
    (hb : ∀ k ≤ Fintype.card γ, ((walkStep E I ^ (k + 1)) (.inr c)).isRight) :
    ∀ n : ℕ, ((walkStep E I ^ n) (.inr c)).isRight := by
  obtain ⟨p, hp1, hple, hper⟩ := walkStep_pow_period_inr_of_bounded E I c hb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rfl
      | succ m =>
          by_cases hm : m ≤ Fintype.card γ
          · exact hb m hm
          · have hsplit : m + 1 = (m + 1 - p) + p := by omega
            rw [hsplit, pow_add, Perm.mul_apply, hper]
            exact ih (m + 1 - p) (by omega)

private theorem isMinOrbitRep_iff {α γ : Type*} [Fintype γ] (rank : γ → ℕ)
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (c : γ) :
    isMinOrbitRep rank E I c = true ↔
      (∀ n : ℕ, ((walkStep E I ^ n) (.inr c)).isRight) ∧
        (∀ (n : ℕ) (c' : γ), (walkStep E I ^ n) (.inr c) = .inr c' → rank c ≤ rank c') := by
  simp only [isMinOrbitRep, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    walkPow_eq_walkStep_pow]
  constructor
  · intro hall
    have hb : ∀ k ≤ Fintype.card γ, ((walkStep E I ^ (k + 1)) (.inr c)).isRight :=
      fun k hk ↦ (hall ⟨k, by omega⟩).1
    obtain ⟨p, hp1, hple, hper⟩ := walkStep_pow_period_inr_of_bounded E I c hb
    refine ⟨walkStep_inr_closed_of_bounded E I c hb, fun n ↦ ?_⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro c' hc'
        by_cases hn : n ≤ Fintype.card γ
        · have h2 := (hall ⟨n, by omega⟩).2
          rw [hc'] at h2
          exact decide_eq_true_eq.mp h2
        · have hsplit : n = (n - p) + p := by omega
          rw [hsplit, pow_add, Perm.mul_apply, hper] at hc'
          exact ih (n - p) (by omega) c' hc'
  · rintro ⟨hclosed, hmin⟩ k
    refine ⟨hclosed (k.val + 1), ?_⟩
    cases hz : (walkStep E I ^ k.val) (.inr c) with
    | inl x => trivial
    | inr c' => exact decide_eq_true_eq.mpr (hmin k.val c' hz)

private theorem walkStep_pow_period_inr {α γ : Type*} [Finite γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (c : γ)
    (hclosed : ∀ n : ℕ, ((walkStep E I ^ n) (.inr c)).isRight) :
    ∃ p ≥ 1, (walkStep E I ^ p) (.inr c) = .inr c := by
  let _ := Fintype.ofFinite γ
  obtain ⟨p, hp1, _, hper⟩ := walkStep_pow_period_inr_of_bounded E I c (fun k _ ↦ hclosed (k + 1))
  exact ⟨p, hp1, hper⟩

theorem not_sameCycle_inr_inv {α γ : Type*} [Finite γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c) (c : γ)
    (hclosed : ∀ n : ℕ, ((walkStep E I ^ n) (.inr c)).isRight) :
    ¬ (walkStep E I).SameCycle (.inr c) (.inr (I c)) := by
  rintro ⟨k, hk⟩
  have hclosed_inv : ∀ n : ℕ, ((walkStep E I ^ n) (.inr (I c))).isRight := by
    intro n
    obtain ⟨p, hp1, hper⟩ := walkStep_pow_period_inr E I c hclosed
    have hpow : ∀ q : ℕ, (walkStep E I ^ (q * p)) (.inr c) = .inr c := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, pow_add, Perm.mul_apply, hper, ih]
    let m := n * p - n
    have hnm : n + m = n * p := by
      have : n ≤ n * p := Nat.le_mul_of_pos_right n (by omega)
      omega
    have hsym := walkStep_symm_orbit E I hI n (.inr (I c))
    have hsum : Perm.sumCongr (1 : Perm α) I (.inr (I c)) = .inr c := by simp [hI]
    rw [hsum] at hsym
    have hstep : (walkStep E I ^ n) ((walkStep E I ^ m) (.inr c)) = .inr c := by
      rw [← Perm.mul_apply, ← pow_add, hnm, hpow n]
    have hinj : Perm.sumCongr (1 : Perm α) I ((walkStep E I ^ n) (.inr (I c))) =
        (walkStep E I ^ m) (.inr c) :=
      (walkStep E I ^ n).injective (hsym.trans hstep.symm)
    have hm := hclosed m
    cases hz : (walkStep E I ^ m) (.inr c) with
    | inl x => rw [hz] at hm; simp at hm
    | inr d =>
        rw [hz] at hinj
        cases hz2 : (walkStep E I ^ n) (.inr (I c)) with
        | inr _ => rfl
        | inl x => rw [hz2] at hinj; cases hinj
  have hnonneg : ∀ (n : ℕ) (d : γ),
      (∀ m : ℕ, ((walkStep E I ^ m) (.inr d)).isRight) →
      (walkStep E I ^ n) (.inr d) ≠ .inr (I d) := by
    intro n d hcl hn
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hsym := walkStep_symm_orbit E I hI q (.inr d)
      have hsum : Perm.sumCongr (1 : Perm α) I (.inr d) = .inr (I d) := rfl
      rw [hsum] at hsym
      have hsplit : (walkStep E I ^ q) ((walkStep E I ^ q) (.inr d)) = .inr (I d) := by
        rw [← Perm.mul_apply, ← pow_add]
        exact hn
      have heq : Perm.sumCongr (1 : Perm α) I ((walkStep E I ^ q) (.inr d)) =
          (walkStep E I ^ q) (.inr d) :=
        (walkStep E I ^ q).injective (hsym.trans hsplit.symm)
      cases hz : (walkStep E I ^ q) (.inr d) with
      | inl x =>
          have h1 := hcl q
          rw [hz] at h1
          simp at h1
      | inr d' =>
          rw [hz] at heq
          exact hIne d' (Sum.inr.inj heq)
    · have hsym := walkStep_symm_orbit E I hI q (.inr d)
      have hsum : Perm.sumCongr (1 : Perm α) I (.inr d) = .inr (I d) := rfl
      rw [hsum] at hsym
      have hsplit : (walkStep E I ^ q) (walkStep E I ((walkStep E I ^ q) (.inr d))) =
          .inr (I d) := by
        calc
          (walkStep E I ^ q) (walkStep E I ((walkStep E I ^ q) (.inr d)))
            = (walkStep E I ^ q * (walkStep E I * walkStep E I ^ q)) (.inr d) := rfl
          _ = (walkStep E I ^ q * (walkStep E I ^ q * walkStep E I)) (.inr d) := by
              rw [pow_mul_comm']
          _ = (walkStep E I ^ (q + (q + 1))) (.inr d) := by
              rw [← pow_succ, ← pow_add]
          _ = .inr (I d) := by
              rw [show q + (q + 1) = 2 * q + 1 by omega]
              exact hn
      have heq : walkStep E I ((walkStep E I ^ q) (.inr d)) =
          Perm.sumCongr (1 : Perm α) I ((walkStep E I ^ q) (.inr d)) :=
        (walkStep E I ^ q).injective (hsplit.trans hsym.symm)
      exact E.apply_ne _ heq
  cases k with
  | ofNat n => exact hnonneg n c hclosed hk
  | negSucc n =>
      rw [zpow_negSucc, Perm.inv_eq_iff_eq] at hk
      have h1 := hk.symm
      rw [← hI c, hI] at h1
      exact hnonneg (n + 1) (I c) hclosed_inv h1

private theorem sameCycle_inr_iff_nat {α γ : Type*} [Finite γ]
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ) (c : γ) (z : α ⊕ γ)
    (hclosed : ∀ n : ℕ, ((walkStep E I ^ n) (.inr c)).isRight) :
    (walkStep E I).SameCycle (.inr c) z ↔
      ∃ n : ℕ, (walkStep E I ^ n) (.inr c) = z := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | ofNat n => exact ⟨n, hk⟩
    | negSucc n =>
        rw [zpow_negSucc, Perm.inv_eq_iff_eq] at hk
        obtain ⟨p, hp1, hper⟩ := walkStep_pow_period_inr E I c hclosed
        have hpow : ∀ q : ℕ, (walkStep E I ^ (q * p)) (.inr c) = .inr c := by
          intro q
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.succ_mul, pow_add, Perm.mul_apply, hper, ih]
        let m := (n + 1) * p - (n + 1)
        have hnm : (n + 1) + m = (n + 1) * p := by
          have : n + 1 ≤ (n + 1) * p := Nat.le_mul_of_pos_right (n + 1) (by omega)
          omega
        refine ⟨m, ?_⟩
        apply (walkStep E I ^ (n + 1)).injective
        rw [← Perm.mul_apply, ← pow_add, hnm, hpow (n + 1), hk]
  · rintro ⟨n, hn⟩
    exact ⟨(n : ℤ), hn⟩

theorem card_quotient_glueRel {α γ : Type*} [Fintype α] [Fintype γ]
    (rank : γ → ℕ) (hrank : Function.Injective rank)
    (E : PerfectMatching (α ⊕ γ)) (I : Perm γ)
    (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c) :
    Nat.card (Quotient (Relation.EqvGen.setoid (GlueRel E I))) =
      Fintype.card α / 2 + glueLoopCount rank E I := by
  classical
  let Q := Quotient (Relation.EqvGen.setoid (GlueRel E I))
  let isOpen : Q → Prop := fun q ↦ ∃ x : α, (⟦.inl x⟧ : Q) = q
  have hsplit : Nat.card Q =
      Nat.card {q : Q // isOpen q} + Nat.card {q : Q // ¬ isOpen q} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl isOpen).symm
  have hopen : Nat.card {q : Q // isOpen q} = Fintype.card α / 2 := by
    have hrel0 : ∀ (M : PerfectMatching α) (x y : α),
        (∀ a b : α, (⟦.inl a⟧ : Q) = ⟦.inl b⟧ ↔ b = a ∨ b = M.val a) →
        (M.val.SameCycle x y ↔ (⟦.inl x⟧ : Q) = ⟦.inl y⟧) := by
      intro M x y hiff
      rw [hiff]
      have hinv_even : ∀ (q : ℕ) (z : α), (M.val ^ (q + q)) z = z := by
        intro q
        induction q with
        | zero => intro z; rfl
        | succ q ih =>
            intro z
            rw [show q + 1 + (q + 1) = (q + q) + 2 by omega, pow_add, Perm.mul_apply, ih,
              pow_two, Perm.mul_apply, M.apply_apply]
      have hinv_odd : ∀ (q : ℕ) (z : α), (M.val ^ (2 * q + 1)) z = M.val z := by
        intro q
        induction q with
        | zero => intro z; simp
        | succ q ih =>
            intro z
            rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega, pow_add, Perm.mul_apply,
              ih, pow_two, Perm.mul_apply, M.apply_apply]
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | ofNat n =>
            change (M.val ^ n) x = y at hk
            rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
            · rw [hinv_even] at hk
              exact Or.inl hk.symm
            · rw [hinv_odd] at hk
              exact Or.inr hk.symm
        | negSucc n =>
            rw [zpow_negSucc, Perm.inv_eq_iff_eq] at hk
            rcases Nat.even_or_odd (n + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
            · rw [hq, hinv_even] at hk
              exact Or.inl hk.symm
            · rw [hq, hinv_odd] at hk
              rw [hk, M.apply_apply]
              exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Perm.SameCycle.refl _ _
        · exact ⟨1, by simp⟩
    let M := glueMatching E I hI hIne
    have hrel : ∀ x y : α, M.val.SameCycle x y ↔ (⟦.inl x⟧ : Q) = ⟦.inl y⟧ :=
      fun x y ↦ hrel0 M x y fun a b ↦ by
        rw [Quotient.eq,
          show (Relation.EqvGen.setoid (GlueRel E I)) (.inl a) (.inl b) ↔
            Relation.EqvGen (GlueRel E I) (.inl a) (.inl b) from Iff.rfl]
        exact eqvGen_glueRel_inl_inl_iff E I hI hIne a b
    let eOpen : Quotient (SameCycle.setoid M.val) ≃ {q : Q // isOpen q} :=
      Equiv.ofBijective
        (Quotient.lift (fun x : α ↦ (⟨⟦.inl x⟧, ⟨x, rfl⟩⟩ : {q : Q // isOpen q}))
          (fun x y hxy ↦ Subtype.ext ((hrel x y).mp hxy)))
        ⟨fun a b hab ↦ by
           induction a using Quotient.ind with | _ x
           induction b using Quotient.ind with | _ y
           exact Quotient.sound ((hrel x y).mpr (Subtype.ext_iff.mp hab)),
         fun ⟨q, ⟨x, hx⟩⟩ ↦ ⟨⟦x⟧, Subtype.ext hx⟩⟩
    rw [← Nat.card_congr eOpen, Nat.card_eq_fintype_card]
    have h2 := M.prop.two_mul_orbitCount
    rw [orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2
    omega
  have hclosed_card : Nat.card {q : Q // ¬ isOpen q} = glueLoopCount rank E I := by
    let MinSet := Finset.univ.filter fun c : γ ↦ isMinOrbitRep rank E I c = true
    have hmap : ∀ c ∈ MinSet, ¬ isOpen (⟦.inr c⟧ : Q) := by
      intro c hc ⟨x, hx⟩
      simp only [MinSet, Finset.mem_filter, Finset.mem_univ, true_and, isMinOrbitRep_iff] at hc
      have hsc : (walkStep E I).SameCycle (.inr c) (.inl x) :=
        ((eqvGen_glueRel_inl_iff E I hI x (.inr c)).mp (Quotient.exact hx)).symm
      obtain ⟨n, hn⟩ := (sameCycle_inr_iff_nat E I c (.inl x) hc.1).mp hsc
      have h1 := hc.1 n
      rw [hn] at h1
      simp at h1
    have hfiber : ∀ q : {q : Q // ¬ isOpen q},
        (MinSet.filter fun c : γ ↦ (⟦.inr c⟧ : Q) = q.val).card = 2 := by
      rintro ⟨q, hq⟩
      induction q using Quotient.ind with | _ z
      rcases z with x | c₀
      · exact False.elim (hq ⟨x, rfl⟩)
      · let Sq := Finset.univ.filter fun d : γ ↦ (⟦.inr d⟧ : Q) = ⟦.inr c₀⟧
        have hSq_closed : ∀ d ∈ Sq, ∀ n : ℕ, ((walkStep E I ^ n) (.inr d)).isRight := by
          intro d hd n
          simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          cases hz : (walkStep E I ^ n) (.inr d) with
          | inr _ => rfl
          | inl x =>
              exfalso
              refine hq ⟨x, ?_⟩
              rw [← hd]
              exact Quotient.sound ((eqvGen_glueRel_inl_iff E I hI x (.inr d)).mpr
                (Perm.SameCycle.symm ⟨(n : ℤ), hz⟩))
        have hc₀_mem : c₀ ∈ Sq := by simp [Sq]
        obtain ⟨c₁, hc₁_mem, hc₁_min⟩ := Finset.exists_min_image Sq rank ⟨c₀, hc₀_mem⟩
        have hc₁_rep : isMinOrbitRep rank E I c₁ = true := by
          rw [isMinOrbitRep_iff]
          refine ⟨hSq_closed c₁ hc₁_mem, fun n d hd ↦ hc₁_min d ?_⟩
          simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁_mem ⊢
          rw [← hc₁_mem]
          refine Quotient.sound ((eqvGen_glueRel_iff E I hI (.inr d) (.inr c₁)).mpr (Or.inl ?_))
          exact (Perm.SameCycle.symm ⟨(n : ℤ), hd⟩)
        let Sq' := Sq.filter fun d : γ ↦ ¬ (walkStep E I).SameCycle (.inr c₁) (.inr d)
        have hcl₁ := hSq_closed c₁ hc₁_mem
        have hIc₁_mem : I c₁ ∈ Sq' := by
          simp only [Sq', Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁_mem ⊢
          refine ⟨?_, not_sameCycle_inr_inv E I hI hIne c₁ hcl₁⟩
          rw [← hc₁_mem]
          exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (by simp [hI])))
        obtain ⟨c₂, hc₂_mem, hc₂_min⟩ := Finset.exists_min_image Sq' rank ⟨I c₁, hIc₁_mem⟩
        have hc₂_Sq : c₂ ∈ Sq := (Finset.mem_filter.mp hc₂_mem).1
        have hc₂_not_c₁ : ¬ (walkStep E I).SameCycle (.inr c₁) (.inr c₂) :=
          (Finset.mem_filter.mp hc₂_mem).2
        have hc₂_rep : isMinOrbitRep rank E I c₂ = true := by
          rw [isMinOrbitRep_iff]
          refine ⟨hSq_closed c₂ hc₂_Sq, fun n d hd ↦ hc₂_min d ?_⟩
          simp only [Sq', Sq, Finset.mem_filter, Finset.mem_univ, true_and] at hc₂_Sq ⊢
          refine ⟨?_, ?_⟩
          · rw [← hc₂_Sq]
            exact Quotient.sound ((eqvGen_glueRel_iff E I hI (.inr d) (.inr c₂)).mpr
              (Or.inl (Perm.SameCycle.symm ⟨(n : ℤ), hd⟩)))
          · intro hsc
            exact hc₂_not_c₁ (hsc.trans (Perm.SameCycle.symm ⟨(n : ℤ), hd⟩))
        have hc₁_ne_c₂ : c₁ ≠ c₂ := fun h ↦ hc₂_not_c₁ (h ▸ Perm.SameCycle.refl _ _)
        have hset : (MinSet.filter fun c : γ ↦ (⟦.inr c⟧ : Q) = ⟦.inr c₀⟧) = {c₁, c₂} := by
          ext c
          simp only [MinSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hc_rep, hc_eq⟩
            have hc_Sq : c ∈ Sq := by simp [Sq, hc_eq]
            by_cases hsc : (walkStep E I).SameCycle (.inr c₁) (.inr c)
            · left
              obtain ⟨n, hn⟩ :=
                (sameCycle_inr_iff_nat E I c (.inr c₁) (hSq_closed c hc_Sq)).mp hsc.symm
              have hle1 := (isMinOrbitRep_iff rank E I c).mp hc_rep |>.2 n c₁ hn
              have hle2 := hc₁_min c hc_Sq
              exact hrank (Nat.le_antisymm hle1 hle2)
            · right
              have hc_Sq' : c ∈ Sq' := Finset.mem_filter.mpr ⟨hc_Sq, hsc⟩
              have hc_eq_c₂ : (⟦.inr c₂⟧ : Q) = ⟦.inr c⟧ :=
                (Finset.mem_filter.mp hc₂_Sq).2.trans hc_eq.symm
              have hsc2 : (walkStep E I).SameCycle (.inr c₂) (.inr c) := by
                rcases (eqvGen_glueRel_iff E I hI (.inr c₂) (.inr c)).mp
                    (Quotient.exact hc_eq_c₂) with h | h
                · exact h
                · exfalso
                  have h1 : (⟦.inr c₁⟧ : Q) = ⟦.inr c₂⟧ :=
                    (Finset.mem_filter.mp hc₁_mem).2.trans (Finset.mem_filter.mp hc₂_Sq).2.symm
                  rcases (eqvGen_glueRel_iff E I hI (.inr c₁) (.inr c₂)).mp (Quotient.exact h1) with
                    h1a | h1b
                  · exact hc₂_not_c₁ h1a
                  · rcases (eqvGen_glueRel_iff E I hI (.inr c₂) (.inr c₁)).mp
                        (Quotient.exact h1.symm) with h2a | h2b
                    · exact hc₂_not_c₁ h2a.symm
                    · exact hsc (h2b.symm.trans h)
              obtain ⟨n, hn⟩ :=
                (sameCycle_inr_iff_nat E I c (.inr c₂) (hSq_closed c hc_Sq)).mp hsc2.symm
              have hle1 := (isMinOrbitRep_iff rank E I c).mp hc_rep |>.2 n c₂ hn
              have hle2 := hc₂_min c hc_Sq'
              exact hrank (Nat.le_antisymm hle1 hle2)
          · rintro (rfl | rfl)
            · exact ⟨hc₁_rep, (Finset.mem_filter.mp hc₁_mem).2⟩
            · exact ⟨hc₂_rep, (Finset.mem_filter.mp hc₂_Sq).2⟩
        rw [hset, Finset.card_pair hc₁_ne_c₂]
    have : Finite Q := Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
    let instF : Fintype {q : Q // ¬ isOpen q} := Fintype.ofFinite _
    let g : MinSet → {q : Q // ¬ isOpen q} := fun ⟨c, hc⟩ ↦ ⟨⟦.inr c⟧, hmap c hc⟩
    have hsum' : MinSet.card =
        ∑ q ∈ (@Finset.univ {q : Q // ¬ isOpen q} instF),
          (MinSet.filter fun c : γ ↦ (⟦.inr c⟧ : Q) = q.val).card := by
      rw [← Finset.card_attach,
        Finset.card_eq_sum_card_fiberwise (f := g) (t := @Finset.univ _ instF)
          (fun _ _ ↦ @Finset.mem_univ _ instF _)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      refine Finset.card_bij (fun c _ ↦ c.val) (fun c hc ↦ ?_) (fun a _ b _ h ↦ Subtype.ext h)
        (fun c hc ↦ ?_)
      · simp only [Finset.mem_filter] at hc
        exact Finset.mem_filter.mpr ⟨c.prop, Subtype.ext_iff.mp hc.2⟩
      · obtain ⟨hcM, hcq⟩ := Finset.mem_filter.mp hc
        exact ⟨⟨c, hcM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hcq⟩, rfl⟩
    have h2 : MinSet.card = 2 * @Fintype.card {q : Q // ¬ isOpen q} instF := by
      rw [hsum']
      simp [hfiber, mul_comm]
    rw [@Nat.card_eq_fintype_card {q : Q // ¬ isOpen q} instF]
    dsimp [glueLoopCount, MinSet] at h2 ⊢
    omega
  rw [hsplit, hopen, hclosed_card]

private theorem eqvGen_glueRel_of_equiv {α₁ γ₁ α₂ γ₂ : Type*}
    (φ : (α₁ ⊕ γ₁) ≃ (α₂ ⊕ γ₂))
    (E₁ : PerfectMatching (α₁ ⊕ γ₁)) (I₁ : Perm γ₁)
    (E₂ : PerfectMatching (α₂ ⊕ γ₂)) (I₂ : Perm γ₂)
    (hE : ∀ z, φ (E₁.val z) = E₂.val (φ z))
    (hI : ∀ z, φ (Perm.sumCongr (1 : Perm α₁) I₁ z) = Perm.sumCongr (1 : Perm α₂) I₂ (φ z))
    (z w : α₁ ⊕ γ₁) :
    Relation.EqvGen (GlueRel E₁ I₁) z w ↔ Relation.EqvGen (GlueRel E₂ I₂) (φ z) (φ w) := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
        refine Relation.EqvGen.rel _ _ ?_
        rcases hab with rfl | rfl
        · exact Or.inl (hI a)
        · exact Or.inr (hE a)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    have hback : ∀ u v : α₂ ⊕ γ₂,
        Relation.EqvGen (GlueRel E₂ I₂) u v →
        Relation.EqvGen (GlueRel E₁ I₁) (φ.symm u) (φ.symm v) := by
      intro u v huv
      induction huv with
      | rel a b hab =>
          refine Relation.EqvGen.rel _ _ ?_
          rcases hab with rfl | rfl
          · left
            apply φ.injective
            rw [hI, φ.apply_symm_apply, φ.apply_symm_apply]
          · right
            apply φ.injective
            simp [hE]
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    simpa using hback (φ z) (φ w) h

/-- Transport a `PerfectMatching α` along an equivalence `e : α ≃ β`. -/
def congrPM {α β : Type*} (e : α ≃ β) (D : PerfectMatching α) : PerfectMatching β :=
  ⟨e.permCongr D.val, isPerfectMatching_iff.mpr
    ⟨fun b ↦ by simp [D.apply_apply],
     fun b hb ↦ D.apply_ne (e.symm b) (e.injective (by simpa using hb))⟩⟩

@[simp] theorem congrPM_val_apply {α β : Type*} (e : α ≃ β) (D : PerfectMatching α) (x : β) :
    (congrPM e D).val x = e (D.val (e.symm x)) := rfl

theorem congrPM_val_apply_apply {α β : Type*} (e : α ≃ β) (D : PerfectMatching α) (x : α) :
    (congrPM e D).val (e x) = e (D.val x) := by
  simp [congrPM]

theorem glueLoopCount_congr_sum {α₁ γ₁ α₂ γ₂ : Type*} [Finite α₁] [Fintype γ₁]
    [Finite α₂] [Fintype γ₂]
    (eα : α₁ ≃ α₂) (eγ : γ₁ ≃ γ₂)
    (rank₁ : γ₁ → ℕ) (hrank₁ : Function.Injective rank₁)
    (rank₂ : γ₂ → ℕ) (hrank₂ : Function.Injective rank₂)
    (E : PerfectMatching (α₁ ⊕ γ₁)) (I : Perm γ₁)
    (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c) :
    glueLoopCount rank₂ (congrPM (Equiv.sumCongr eα eγ) E) (eγ.permCongr I) =
      glueLoopCount rank₁ E I := by
  let _ := Fintype.ofFinite α₁
  let _ := Fintype.ofFinite α₂
  let φ := Equiv.sumCongr eα eγ
  let E₂ : PerfectMatching (α₂ ⊕ γ₂) := congrPM φ E
  have hI₂ : ∀ c, (eγ.permCongr I) ((eγ.permCongr I) c) = c := fun c ↦ by simp [hI]
  have hI₂ne : ∀ c, (eγ.permCongr I) c ≠ c := fun c hc ↦
    hIne (eγ.symm c) (eγ.injective (by simpa using hc))
  have hiff := eqvGen_glueRel_of_equiv φ E I E₂ (eγ.permCongr I)
    (fun z ↦ by simp [E₂, congrPM])
    (fun z ↦ by rcases z with a | c <;> simp [φ])
  let eQ : Quotient (Relation.EqvGen.setoid (GlueRel E I)) ≃
      Quotient (Relation.EqvGen.setoid (GlueRel E₂ (eγ.permCongr I))) :=
    Quotient.congr φ fun z w ↦ hiff z w
  have hc1 := card_quotient_glueRel rank₁ hrank₁ E I hI hIne
  have hc2 := card_quotient_glueRel rank₂ hrank₂ E₂ (eγ.permCongr I) hI₂ hI₂ne
  have hq : Nat.card (Quotient (Relation.EqvGen.setoid (GlueRel E I))) =
      Nat.card (Quotient (Relation.EqvGen.setoid (GlueRel E₂ (eγ.permCongr I)))) :=
    Nat.card_congr eQ
  have ha : Fintype.card α₁ = Fintype.card α₂ := Fintype.card_congr eα
  dsimp only [E₂, φ] at hq hc2
  omega

theorem glueMatching_congr_sum {α₁ γ₁ α₂ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (eα : α₁ ≃ α₂) (eγ : γ₁ ≃ γ₂)
    (E : PerfectMatching (α₁ ⊕ γ₁)) (I : Perm γ₁)
    (hI : ∀ c, I (I c) = c) (hIne : ∀ c, I c ≠ c)
    (hI₂ : ∀ c, (eγ.permCongr I) ((eγ.permCongr I) c) = c)
    (hI₂ne : ∀ c, (eγ.permCongr I) c ≠ c) :
    glueMatching (congrPM (Equiv.sumCongr eα eγ) E) (eγ.permCongr I) hI₂ hI₂ne =
      congrPM eα (glueMatching E I hI hIne) := by
  let φ := Equiv.sumCongr eα eγ
  let E₂ : PerfectMatching (α₂ ⊕ γ₂) := congrPM φ E
  have hiff := eqvGen_glueRel_of_equiv φ E I E₂ (eγ.permCongr I)
    (fun z ↦ by simp [E₂, congrPM])
    (fun z ↦ by rcases z with a | c <;> simp [φ])
  refine Subtype.ext (Equiv.ext fun x₂ ↦ ?_)
  obtain ⟨x, rfl⟩ := eα.surjective x₂
  have hrel : Relation.EqvGen (GlueRel E I) (.inl x)
      (.inl ((glueMatching E I hI hIne).val x)) :=
    (eqvGen_glueRel_inl_inl_iff E I hI hIne x _).mpr (Or.inr rfl)
  have hrel2 : Relation.EqvGen (GlueRel E₂ (eγ.permCongr I)) (.inl (eα x))
      (.inl (eα ((glueMatching E I hI hIne).val x))) :=
    (hiff (.inl x) (.inl _)).mp hrel
  rcases (eqvGen_glueRel_inl_inl_iff E₂ (eγ.permCongr I) hI₂ hI₂ne (eα x) _).mp hrel2 with
    heq | heq
  · exact False.elim ((glueMatching E I hI hIne).apply_ne x (eα.injective heq))
  · have hres := heq.symm
    dsimp only [E₂, φ] at hres
    simpa [congrPM] using hres


end Gluing

end Papers.arxiv_2508_10410

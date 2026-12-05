module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Ignacij Jereb, Alex Simpson, "Safety,
   Relative Tightness and the Probabilistic Frame Rule", arXiv:2506.01626,
   https://arxiv.org/abs/2506.01626, DOI: https://doi.org/10.46298/entics.16743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Conditioning
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Mathematical Preliminaries: Sample Spaces, Independence, Conditioning, and States

Formalization of Section 2 (`section:preliminaries`) and the state-masking operation from
Section 6 (`equation:masking`) of Jereb & Simpson, *Safety, Relative Tightness and the
Probabilistic Frame Rule* (`arXiv:2506.01626`).

## Main definitions

* `SampleSpace`: discrete sample space with strictly positive probability mass on every outcome.
* `SampleSpaceHom`: morphism of sample spaces preserving pushforward distributions.
* `rvDist`, `rvSupp`, `eventProb`: distribution, support, and event probability of a random
  variable.
* `Indep`, `CondIndep`: independence and conditional independence of random variables.
* `condSampleSpace`, `condRV`: conditioned sample space `Ω_{|S=a}` and conditioned random variable.
* `State`: finite partial functions `Var ⇀ ℤ` with pointwise extension order (`PartialOrder`),
  restriction `State.restrict`, update `State.update`, and masking `State.mask`.
* `RandomState.IsTotalOn`, `RandomState.restrict`, `RandomState.projectVar`: totality,
  restriction, and variable projection for random states.

## Main results

* `SampleSpaceHom.surjective`: every morphism of sample spaces is surjective.
* `Indep.comp_right`: Equation (1) (`indep-function`).
* `indep_iff_cond_eq`: Equation (2) (`independence-via-conditioning`).
* `indep_pair_of_condIndep`: Equation (4) (`cond-indep-rule`).
* `indep_iff_indepFun`: bridge to Mathlib's `ProbabilityTheory.IndepFun`.
* `rvDist_condRV_eq_conditionalSnd`: bridge to `Cslib.Probability.PMF.conditionalSnd`.
* `State.mask_eq_of_le`: Equation (15) (`equation:masking`).
-/

public section

namespace Papers.arxiv_2506_01626

open scoped ENNReal

universe u v w

/-! ### Sample spaces and morphisms -/

/-- A discrete sample space equipped with a probability distribution whose support is the whole
carrier (no zero-probability outcomes). -/
structure SampleSpace : Type (u + 1) where
  /-- The underlying set of outcomes. -/
  Carrier : Type u
  /-- The discrete probability distribution on outcomes. -/
  prob : PMF Carrier
  /-- Every outcome in the sample space has strictly positive probability. -/
  fullSupport : ∀ ω : Carrier, prob ω ≠ 0

instance : CoeSort SampleSpace.{u} (Type u) :=
  ⟨SampleSpace.Carrier⟩

namespace SampleSpace

/-- The probability support of a sample space is the entire carrier. -/
@[simp]
theorem support_prob (Ω : SampleSpace.{u}) : Ω.prob.support = Set.univ := by
  ext ω
  simp [PMF.mem_support_iff, Ω.fullSupport ω]

/-- Every sample space is nonempty. -/
theorem nonempty (Ω : SampleSpace.{u}) : Nonempty Ω := by
  obtain ⟨ω, _⟩ := Ω.prob.support_nonempty
  exact ⟨ω⟩

/-- Every sample space is countable. -/
theorem countable (Ω : SampleSpace.{u}) : Countable Ω := by
  have h := Ω.prob.support_countable
  rw [support_prob] at h
  exact Set.countable_univ_iff.mp h

/-- Point-mass sample space on `PUnit`. -/
@[expose] noncomputable def punit : SampleSpace.{u} where
  Carrier := PUnit.{u + 1}
  prob := PMF.pure PUnit.unit
  fullSupport ω := by
    cases ω
    simp

/-- Canonical sample space supported on the support of an arbitrary `PMF`. -/
@[expose] noncomputable def ofPMF {A : Type u} (μ : PMF A) : SampleSpace.{u} where
  Carrier := {a : A // a ∈ μ.support}
  prob :=
    ⟨fun a ↦ μ a.1, CompleteLattice.summable.hasSum_iff.mpr <| by
      rw [tsum_subtype (s := μ.support) (f := fun a ↦ μ a)]
      have h : ∀ a, μ.support.indicator (fun x ↦ μ x) a = μ a := by
        intro a
        by_cases ha : a ∈ μ.support
        · simp [Set.indicator_of_mem ha]
        · simp [(PMF.apply_eq_zero_iff μ a).mpr ha]
      simp_rw [h]
      exact μ.tsum_coe⟩
  fullSupport a := (PMF.mem_support_iff μ a.1).mp a.2

/-- Projection from `SampleSpace.ofPMF μ` back to `A`. -/
def ofPMFVal {A : Type u} (μ : PMF A) : SampleSpace.ofPMF μ → A :=
  Subtype.val

end SampleSpace

/-- A morphism of sample spaces `q : Ω' ↠ Ω` satisfying `q_!(p_{Ω'}) = p_Ω`. -/
structure SampleSpaceHom (Ω' Ω : SampleSpace.{u}) : Type u where
  /-- The underlying map between sample space carriers. -/
  toFun : Ω' → Ω
  /-- Pushforward preservation `q_!(p_{Ω'}) = p_Ω`. -/
  map_prob : Ω'.prob.map toFun = Ω.prob

instance {Ω' Ω : SampleSpace.{u}} : FunLike (SampleSpaceHom Ω' Ω) Ω' Ω where
  coe := SampleSpaceHom.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

namespace SampleSpaceHom

/-- Extensionality for sample space morphisms. -/
@[ext]
theorem ext {Ω' Ω : SampleSpace.{u}} {q₁ q₂ : SampleSpaceHom Ω' Ω}
    (h : ∀ ω, q₁ ω = q₂ ω) : q₁ = q₂ :=
  DFunLike.ext q₁ q₂ h

/-- Pushforward preservation stated via `DFunLike` coercion. -/
@[simp]
theorem map_prob_coe {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω) :
    Ω'.prob.map (⇑q) = Ω.prob :=
  q.map_prob

/-- Every morphism of sample spaces is surjective (Section 2). -/
theorem surjective {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω) :
    Function.Surjective q := by
  intro ω
  have hmem : ω ∈ (Ω'.prob.map (⇑q)).support := by
    rw [q.map_prob_coe, PMF.mem_support_iff]
    exact Ω.fullSupport ω
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨ω', _, hq⟩ := hmem
  exact ⟨ω', hq⟩

/-- Identity morphism on a sample space. -/
def id (Ω : SampleSpace.{u}) : SampleSpaceHom Ω Ω where
  toFun := _root_.id
  map_prob := PMF.map_id Ω.prob

/-- Composition of sample space morphisms. -/
def comp {Ω'' Ω' Ω : SampleSpace.{u}} (q₂ : SampleSpaceHom Ω' Ω)
    (q₁ : SampleSpaceHom Ω'' Ω') : SampleSpaceHom Ω'' Ω where
  toFun := q₂ ∘ q₁
  map_prob := by
    rw [← PMF.map_comp, q₁.map_prob_coe, q₂.map_prob_coe]

end SampleSpaceHom

/-! ### Distributions, supports, events, and independence -/

/-- The pushforward distribution `p_S := S_!(p_Ω)` of a random variable `S : Ω → A`. -/
noncomputable def rvDist {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A) : PMF A :=
  Ω.prob.map S

/-- The support `Supp(S) := Supp(p_S)` of a random variable `S : Ω → A`. -/
@[expose] noncomputable def rvSupp {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A) : Set A :=
  (rvDist Ω S).support

/-- The probability `Pr[P]` of an event `P : Ω → Prop`. -/
noncomputable def eventProb (Ω : SampleSpace.{u}) (P : Ω → Prop) : ℝ≥0∞ :=
  Ω.prob.toOuterMeasure {ω | P ω}

/-- Evaluation formula for `rvDist`. -/
theorem rvDist_apply {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A) (a : A) :
    rvDist Ω S a = ∑' ω : Ω, by classical exact if a = S ω then Ω.prob ω else 0 := by
  classical
  exact PMF.map_apply S Ω.prob a

/-- Pushforward functoriality `p_{f ∘ S} = f_!(p_S)`. -/
theorem rvDist_comp {A : Type v} {B : Type w} (Ω : SampleSpace.{u}) (S : Ω → A) (f : A → B) :
    rvDist Ω (f ∘ S) = (rvDist Ω S).map f := by
  exact (PMF.map_comp S Ω.prob f).symm

/-- Invariance of `rvDist` under a sample space morphism. -/
theorem rvDist_comp_hom {A : Type v} {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → A) :
    rvDist Ω' (S ∘ q) = rvDist Ω S := by
  rw [rvDist, ← PMF.map_comp, q.map_prob_coe, rvDist]

/-- Because `Ω` has full support, `a ∈ Supp(S)` iff `a` lies in the range of `S`. -/
theorem mem_rvSupp_iff {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A) (a : A) :
    a ∈ rvSupp Ω S ↔ ∃ ω : Ω, S ω = a := by
  simp [rvSupp, rvDist]

/-- Invariance of `rvSupp` under a sample space morphism. -/
theorem rvSupp_comp_hom {A : Type v} {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → A) :
    rvSupp Ω' (S ∘ q) = rvSupp Ω S := by
  simp only [rvSupp, rvDist_comp_hom]

/-- The support of any random variable is nonempty. -/
theorem rvSupp_nonempty {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A) :
    (rvSupp Ω S).Nonempty :=
  (rvDist Ω S).support_nonempty

/-- An event holds with probability `1` iff it holds at every outcome of `Ω`. -/
theorem eventProb_eq_one_iff (Ω : SampleSpace.{u}) (P : Ω → Prop) :
    eventProb Ω P = 1 ↔ ∀ ω : Ω, P ω := by
  rw [eventProb, PMF.toOuterMeasure_apply_eq_one_iff, SampleSpace.support_prob]
  simp [Set.univ_subset_iff, Set.eq_univ_iff_forall]

/-- An event has probability `0` iff it holds at no outcome of `Ω`. -/
theorem eventProb_eq_zero_iff (Ω : SampleSpace.{u}) (P : Ω → Prop) :
    eventProb Ω P = 0 ↔ ∀ ω : Ω, ¬ P ω := by
  rw [eventProb, PMF.toOuterMeasure_apply_eq_zero_iff, SampleSpace.support_prob]
  simp [Set.disjoint_left]

/-- Event probabilities are invariant under sample space morphisms. -/
theorem eventProb_comp_hom {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω) (P : Ω → Prop) :
    eventProb Ω' (fun ω' ↦ P (q ω')) = eventProb Ω P := by
  classical
  rw [eventProb, eventProb, ← q.map_prob_coe]
  exact (PMF.toOuterMeasure_map_apply (⇑q) Ω'.prob {ω | P ω}).symm

/-- Canonical morphism from `Ω` onto `SampleSpace.ofPMF (rvDist Ω S)` induced by `S`. -/
noncomputable def rvDistHom {A : Type u} (Ω : SampleSpace.{u}) (S : Ω → A) :
    SampleSpaceHom Ω (SampleSpace.ofPMF (rvDist Ω S)) where
  toFun ω := ⟨S ω, (mem_rvSupp_iff Ω S (S ω)).mpr ⟨ω, rfl⟩⟩
  map_prob := by
    classical
    refine PMF.ext fun ⟨a, ha⟩ ↦ ?_
    let f : Ω → {x : A // x ∈ (rvDist Ω S).support} :=
      fun ω ↦ ⟨S ω, (mem_rvSupp_iff Ω S (S ω)).mpr ⟨ω, rfl⟩⟩
    change (Ω.prob.map f) ⟨a, ha⟩ = rvDist Ω S a
    rw [PMF.map_apply, rvDist_apply]
    congr 1
    ext ω
    by_cases h : a = S ω
    · simp [f, h]
    · simp only [f, h, ite_false, ite_eq_right_iff]
      intro heq
      exact absurd (congr_arg Subtype.val heq) h

/-- Evaluation of `rvDistHom`: projecting back recovers `S`. -/
theorem val_rvDistHom {A : Type u} (Ω : SampleSpace.{u}) (S : Ω → A) (ω : Ω) :
    (rvDistHom Ω S ω).1 = S ω := by
  rfl

/-- `S` factors as `SampleSpace.ofPMFVal (rvDist Ω S) ∘ rvDistHom Ω S`. -/
theorem eq_val_comp_rvDistHom {A : Type u} (Ω : SampleSpace.{u}) (S : Ω → A) :
    S = SampleSpace.ofPMFVal (rvDist Ω S) ∘ rvDistHom Ω S := by
  rfl

/-- Independence `S ⊥⊥ T` of two random variables over a common sample space `Ω`. -/
def Indep {A : Type v} {B : Type w} (Ω : SampleSpace.{u}) (S : Ω → A) (T : Ω → B) : Prop :=
  ∀ (a : A) (b : B), rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) = rvDist Ω S a * rvDist Ω T b

/-- Pointwise factorization characterization of independence `S ⊥⊥ T`. -/
theorem indep_iff {A : Type v} {B : Type w} (Ω : SampleSpace.{u}) (S : Ω → A) (T : Ω → B) :
    Indep Ω S T ↔
      ∀ (a : A) (b : B), rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) = rvDist Ω S a * rvDist Ω T b :=
  Iff.rfl

namespace Indep

/-- Independence is symmetric. -/
theorem symm {A : Type v} {B : Type w} {Ω : SampleSpace.{u}} {S : Ω → A} {T : Ω → B}
    (h : Indep Ω S T) : Indep Ω T S := by
  intro b a
  have hswap : rvDist Ω (fun ω ↦ (T ω, S ω)) (b, a) =
      rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) := by
    classical
    simp only [rvDist_apply, Prod.mk.injEq, and_comm]
  rw [hswap, h a b, mul_comm]

/-- Equation (1) (`indep-function`): post-composing the right factor preserves independence. -/
theorem comp_right {A : Type v} {B : Type w} {C : Type*} {Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} (h : Indep Ω S T) (f : B → C) :
    Indep Ω S (f ∘ T) := by
  intro a c
  classical
  have h1 : rvDist Ω (fun ω ↦ (S ω, (f ∘ T) ω)) (a, c) =
      ((rvDist Ω (fun ω ↦ (S ω, T ω))).map (Prod.map id f)) (a, c) := by
    simpa [rvDist] using (congr_fun (congr_arg DFunLike.coe
      (PMF.map_comp (fun ω ↦ (S ω, T ω)) Ω.prob (Prod.map id f))) (a, c)).symm
  rw [h1, PMF.map_apply, tsum_prod']
  have hsplit : ∀ a' : A,
      (∑' b : B, if (a, c) = Prod.map id f (a', b) then
        rvDist Ω (fun ω ↦ (S ω, T ω)) (a', b) else 0) =
      if a' = a then ∑' b : B, if c = f b then rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) else 0
      else 0 := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      simp [Prod.map]
    · simp [Prod.map, Ne.symm ha, ha]
  have h2 : (∑' a' : A, ∑' b : B,
      if (a, c) = Prod.map id f (a', b) then rvDist Ω (fun ω ↦ (S ω, T ω)) (a', b) else 0) =
      ∑' b : B, if c = f b then rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) else 0 := by
    simp_rw [hsplit]
    exact tsum_ite_eq a _
  trans (∑' b : B, if c = f b then rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) else 0)
  · convert h2
  · simp_rw [h a]
    have h3 : (∑' b : B, if c = f b then rvDist Ω S a * rvDist Ω T b else 0) =
        rvDist Ω S a * ∑' b : B, if c = f b then rvDist Ω T b else 0 := by
      rw [← ENNReal.tsum_mul_left]
      congr 1
      ext b
      split_ifs <;> simp
    rw [h3, rvDist_comp, PMF.map_apply]

/-- Post-composing the left factor preserves independence. -/
theorem comp_left {A : Type v} {B : Type w} {C : Type*} {Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} (h : Indep Ω S T) (f : A → C) :
    Indep Ω (f ∘ S) T :=
  (h.symm.comp_right f).symm

/-- Pre-composing both variables with a sample space morphism preserves independence. -/
theorem comp_hom {A : Type v} {B : Type w} {Ω' Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} (q : SampleSpaceHom Ω' Ω) (h : Indep Ω S T) :
    Indep Ω' (S ∘ q) (T ∘ q) := by
  intro a b
  have hpair : (fun ω' ↦ ((S ∘ q) ω', (T ∘ q) ω')) = (fun ω ↦ (S ω, T ω)) ∘ q := rfl
  rw [hpair, rvDist_comp_hom, rvDist_comp_hom, rvDist_comp_hom]
  exact h a b

/-- Sample space morphisms reflect independence. -/
theorem of_comp_hom {A : Type v} {B : Type w} {Ω' Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} (q : SampleSpaceHom Ω' Ω) (h : Indep Ω' (S ∘ q) (T ∘ q)) :
    Indep Ω S T := by
  intro a b
  have hpair : (fun ω' ↦ ((S ∘ q) ω', (T ∘ q) ω')) = (fun ω ↦ (S ω, T ω)) ∘ q := rfl
  have hab := h a b
  rw [hpair, rvDist_comp_hom, rvDist_comp_hom, rvDist_comp_hom] at hab
  exact hab

/-- Self-independence characterizes deterministic (almost surely constant) random variables. -/
theorem self_iff_exists_pure {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A) :
    Indep Ω S S ↔ ∃ a : A, rvDist Ω S = PMF.pure a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := rvSupp_nonempty Ω S
    refine ⟨a, ?_⟩
    have hdiag : rvDist Ω (fun ω ↦ (S ω, S ω)) (a, a) = rvDist Ω S a := by
      classical
      simp only [rvDist_apply, Prod.mk.injEq, and_self]
    have hmul : rvDist Ω S a = rvDist Ω S a * rvDist Ω S a := hdiag.symm.trans (h a a)
    have hne0 : rvDist Ω S a ≠ 0 := (PMF.mem_support_iff _ _).mp ha
    have hneTop : rvDist Ω S a ≠ ⊤ := PMF.apply_ne_top _ _
    have hone : rvDist Ω S a = 1 := by
      have h1 : rvDist Ω S a * 1 = rvDist Ω S a * rvDist Ω S a := by simpa using hmul
      exact ((ENNReal.mul_right_inj hne0 hneTop).mp h1).symm
    have hsupp : (rvDist Ω S).support = {a} := (PMF.apply_eq_one_iff (rvDist Ω S) a).mp hone
    ext x
    by_cases hx : x = a
    · subst hx
      simp [hone]
    · have hnot : x ∉ (rvDist Ω S).support := by
        rw [hsupp]
        exact hx
      have hzero : rvDist Ω S x = 0 := (PMF.apply_eq_zero_iff (rvDist Ω S) x).mpr hnot
      simp [hzero, hx]
  · rintro ⟨a₀, hpure⟩ a b
    classical
    have hconst : ∀ ω : Ω, S ω = a₀ := by
      intro ω
      have hmem : S ω ∈ (rvDist Ω S).support := (mem_rvSupp_iff Ω S (S ω)).mpr ⟨ω, rfl⟩
      rw [hpure, PMF.support_pure] at hmem
      exact hmem
    simp only [hpure, PMF.pure_apply, rvDist_apply, hconst]
    by_cases ha : a = a₀ <;> by_cases hb : b = a₀ <;> simp [ha, hb, Ω.prob.tsum_coe]

end Indep

private theorem tsum_preimage_eq_tsum_rvDist {A : Type v} (Ω : SampleSpace.{u})
    (S : Ω → A) (s : Set A) :
    (∑' ω : Ω, by classical exact if ω ∈ S ⁻¹' s then Ω.prob ω else 0) =
      ∑' a : A, by classical exact if a ∈ s then rvDist Ω S a else 0 := by
  classical
  have hre : ∀ a : A, (if a ∈ s then rvDist Ω S a else 0) =
      ∑' ω : Ω, if a = S ω ∧ a ∈ s then Ω.prob ω else 0 := by
    intro a
    by_cases ha : a ∈ s
    · simp only [ha, ite_true, rvDist_apply, and_true]
    · simp only [ha, ite_false, and_false]
      symm
      exact tsum_eq_zero_iff.mpr fun _ ↦ rfl
  simp_rw [hre]
  rw [tsum_comm]
  congr 1
  ext ω
  by_cases hs : S ω ∈ s
  · have hstep : ∀ a : A, (if a = S ω ∧ a ∈ s then Ω.prob ω else 0) =
        if a = S ω then Ω.prob ω else 0 := by
      intro a
      by_cases ha : a = S ω
      · subst ha
        simp [hs]
      · simp [ha]
    simp_rw [hstep, Set.mem_preimage, hs, ite_true]
    exact (tsum_ite_eq (S ω) (fun _ ↦ Ω.prob ω)).symm
  · simp only [Set.mem_preimage, hs, ite_false]
    symm
    apply tsum_eq_zero_iff.mpr
    intro a
    by_cases ha : a = S ω
    · subst ha
      simp [hs]
    · simp [ha]

/-- Bridge to Mathlib's `ProbabilityTheory.IndepFun` under discrete measurable spaces. -/
theorem indep_iff_indepFun {A : Type v} {B : Type w} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) :
    Indep Ω S T ↔
      @ProbabilityTheory.IndepFun Ω A B ⊤ ⊤ ⊤ S T (@PMF.toMeasure Ω ⊤ Ω.prob) := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSpace B := ⊤
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  have hmeas : ∀ E : Set Ω, @PMF.toMeasure Ω ⊤ Ω.prob E =
      ∑' ω : Ω, if ω ∈ E then Ω.prob ω else 0 := fun E ↦ by
    rw [PMF.toMeasure_apply_eq_tsum]
    rfl
  constructor
  · intro h s t _ _
    rw [hmeas, hmeas, hmeas]
    have hpairPre : S ⁻¹' s ∩ T ⁻¹' t = (fun ω ↦ (S ω, T ω)) ⁻¹' (s ×ˢ t) := rfl
    rw [hpairPre, tsum_preimage_eq_tsum_rvDist Ω (fun ω ↦ (S ω, T ω)) (s ×ˢ t),
      tsum_preimage_eq_tsum_rvDist Ω S s, tsum_preimage_eq_tsum_rvDist Ω T t]
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    congr 1
    ext a
    rw [← ENNReal.tsum_mul_left]
    congr 1
    ext b
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb, h a b]
  · intro h a b
    have hab := h {a} {b} trivial trivial
    rw [hmeas, hmeas, hmeas] at hab
    simpa [rvDist_apply, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, eq_comm] using hab

/-! ### Conditioning and conditional independence -/

/-- The conditioned sample space `Ω_{|S=a}` for `a ∈ Supp(S)` (Section 2). -/
@[expose] noncomputable def condSampleSpace {A : Type v} (Ω : SampleSpace.{u}) (S : Ω → A)
    (a : A) (ha : a ∈ rvSupp Ω S) : SampleSpace.{u} where
  Carrier := {ω : Ω // S ω = a}
  prob :=
    ⟨fun ω ↦ Ω.prob ω.1 / rvDist Ω S a, CompleteLattice.summable.hasSum_iff.mpr <| by
      classical
      have hdiv : (∑' ω : {ω : Ω // S ω = a}, Ω.prob ω.1 / rvDist Ω S a) =
          (∑' ω : {ω : Ω // S ω = a}, Ω.prob ω.1) / rvDist Ω S a := by
        simp_rw [div_eq_mul_inv]
        exact ENNReal.tsum_mul_right
      rw [hdiv]
      have hsum : (∑' ω : {ω : Ω // S ω = a}, Ω.prob ω.1) = rvDist Ω S a := by
        have hsub : (∑' ω : {ω : Ω // S ω = a}, Ω.prob ω.1) =
            ∑' ω : Ω, ({x : Ω | S x = a}).indicator (fun x ↦ Ω.prob x) ω :=
          tsum_subtype {x : Ω | S x = a} (fun x ↦ Ω.prob x)
        rw [hsub, rvDist_apply]
        congr 1
        ext ω
        by_cases hω : S ω = a
        · simp [Set.indicator, hω]
        · simp [Set.indicator, hω, Ne.symm hω]
      rw [hsum]
      exact ENNReal.div_self ((PMF.mem_support_iff _ _).mp ha) (PMF.apply_ne_top _ _)⟩
  fullSupport ω :=
    ENNReal.div_ne_zero.mpr ⟨Ω.fullSupport ω.1, PMF.apply_ne_top _ _⟩

/-- The conditioned random variable `T_{|S=a} : Ω_{|S=a} → B`. -/
def condRV {A : Type v} {B : Type w} {Ω : SampleSpace.{u}} {S : Ω → A}
    {a : A} {ha : a ∈ rvSupp Ω S} (T : Ω → B) :
    condSampleSpace Ω S a ha → B :=
  fun ω ↦ T ω.1

/-- Evaluation of `condRV`. -/
theorem condRV_apply {A : Type v} {B : Type w} {Ω : SampleSpace.{u}} {S : Ω → A}
    {a : A} {ha : a ∈ rvSupp Ω S} (T : Ω → B) (ω : condSampleSpace Ω S a ha) :
    condRV (ha := ha) T ω = T ω.1 := by
  rfl

/-- Explicit formula for the distribution of a conditioned random variable. -/
theorem rvDist_condRV {A : Type v} {B : Type w} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (a : A) (ha : a ∈ rvSupp Ω S) (b : B) :
    rvDist (condSampleSpace Ω S a ha) (condRV (ha := ha) T) b =
      rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) / rvDist Ω S a := by
  classical
  rw [rvDist_apply, rvDist_apply]
  change (∑' ω : {ω : Ω // S ω = a}, if b = T ω.1 then Ω.prob ω.1 / rvDist Ω S a else 0) = _
  have h1 : (∑' ω : {ω : Ω // S ω = a}, if b = T ω.1 then Ω.prob ω.1 / rvDist Ω S a else 0) =
      (∑' ω : {ω : Ω // S ω = a}, if b = T ω.1 then Ω.prob ω.1 else 0) / rvDist Ω S a := by
    simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    congr 1
    ext ω
    split_ifs <;> simp
  rw [h1]
  congr 1
  have hsub : (∑' ω : {ω : Ω // S ω = a}, if b = T ω.1 then Ω.prob ω.1 else 0) =
      ∑' ω : Ω, ({x : Ω | S x = a}).indicator (fun x ↦ if b = T x then Ω.prob x else 0) ω :=
    tsum_subtype {x : Ω | S x = a} (fun x ↦ if b = T x then Ω.prob x else 0)
  rw [hsub]
  congr 1
  ext ω
  by_cases hS : S ω = a
  · simp [Set.indicator, hS]
  · simp [Set.indicator, hS, Ne.symm hS]

/-- Bridge between `rvDist_condRV` and `Cslib.Probability.PMF.conditionalSnd`. -/
theorem rvDist_condRV_eq_conditionalSnd {A : Type v} {B : Type w} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (a : A) (ha : a ∈ rvSupp Ω S) :
    rvDist (condSampleSpace Ω S a ha) (condRV (ha := ha) T) =
      Cslib.Probability.PMF.conditionalSnd (rvDist Ω (fun ω ↦ (S ω, T ω))) a := by
  have hfst : (rvDist Ω (fun ω ↦ (S ω, T ω))).map Prod.fst = rvDist Ω S := by
    rw [rvDist, PMF.map_comp]
    rfl
  have ha' : a ∈ ((rvDist Ω (fun ω ↦ (S ω, T ω))).map Prod.fst).support := by
    rw [hfst]
    exact ha
  ext b
  rw [rvDist_condRV, Cslib.Probability.PMF.conditionalSnd_apply _ a ha' b, hfst]

/-- Pushing forward a conditioned random variable commutes with conditioning. -/
theorem rvDist_condRV_comp {A : Type v} {B : Type w} {C : Type*} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (f : B → C) (a : A) (ha : a ∈ rvSupp Ω S) :
    rvDist (condSampleSpace Ω S a ha) (condRV (ha := ha) (f ∘ T)) =
      (rvDist (condSampleSpace Ω S a ha) (condRV (ha := ha) T)).map f :=
  rvDist_comp (condSampleSpace Ω S a ha) (condRV (ha := ha) T) f

/-- Restricting a sample space morphism `q : Ω' ↠ Ω` to the fiber `S = a` yields a sample space
morphism between conditioned sample spaces. -/
noncomputable def SampleSpaceHom.cond {A : Type v} {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → A) (a : A) (ha : a ∈ rvSupp Ω S) :
    SampleSpaceHom
      (condSampleSpace Ω' (S ∘ q) a (by rwa [rvSupp_comp_hom]))
      (condSampleSpace Ω S a ha) where
  toFun ω' := ⟨q ω'.1, ω'.2⟩
  map_prob := by
    classical
    refine PMF.ext fun ⟨ω, hω⟩ ↦ ?_
    have hmap : ((condSampleSpace Ω' (S ∘ q) a (by rwa [rvSupp_comp_hom])).prob.map
        (fun ω' : {x : Ω' // S (q x) = a} ↦ (⟨q ω'.1, ω'.2⟩ : {x : Ω // S x = a})))
        ⟨ω, hω⟩ =
        ∑' ω' : {x : Ω' // S (q x) = a},
          if (⟨ω, hω⟩ : {x : Ω // S x = a}) = ⟨q ω'.1, ω'.2⟩ then
            Ω'.prob ω'.1 / rvDist Ω' (S ∘ q) a else 0 :=
      by
        convert PMF.map_apply
          (fun ω' : {x : Ω' // S (q x) = a} ↦ (⟨q ω'.1, ω'.2⟩ : {x : Ω // S x = a}))
          (condSampleSpace Ω' (S ∘ q) a (by rwa [rvSupp_comp_hom])).prob ⟨ω, hω⟩ using 2
        ext ω'
        split_ifs <;> rfl
    change ((condSampleSpace Ω' (S ∘ q) a (by rwa [rvSupp_comp_hom])).prob.map
        (fun ω' : {x : Ω' // S (q x) = a} ↦ (⟨q ω'.1, ω'.2⟩ : {x : Ω // S x = a})))
        ⟨ω, hω⟩ = Ω.prob ω / rvDist Ω S a
    rw [hmap, rvDist_comp_hom]
    have hdiv : (∑' ω' : {x : Ω' // S (q x) = a},
        if (⟨ω, hω⟩ : {x : Ω // S x = a}) = ⟨q ω'.1, ω'.2⟩ then
          Ω'.prob ω'.1 / rvDist Ω S a else 0) =
        (∑' ω' : {x : Ω' // S (q x) = a},
          if ω = q ω'.1 then Ω'.prob ω'.1 else 0) / rvDist Ω S a := by
      simp_rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      congr 1
      ext ω'
      by_cases h : ω = q ω'.1 <;> simp [h]
    rw [hdiv]
    congr 1
    have hsub : (∑' ω' : {x : Ω' // S (q x) = a}, if ω = q ω'.1 then Ω'.prob ω'.1 else 0) =
        ∑' x : Ω', ({x : Ω' | S (q x) = a}).indicator
          (fun x ↦ if ω = q x then Ω'.prob x else 0) x :=
      tsum_subtype {x : Ω' | S (q x) = a} (fun x ↦ if ω = q x then Ω'.prob x else 0)
    rw [hsub]
    have hqω : Ω.prob ω = ∑' x : Ω', if ω = q x then Ω'.prob x else 0 := by
      rw [← q.map_prob_coe, PMF.map_apply]
    rw [hqω]
    congr 1
    ext x
    by_cases hx : ω = q x
    · subst hx
      simp [Set.indicator, hω]
    · simp [Set.indicator, hx]

/-- Conditioning commutes with sample space morphisms at the carrier level. -/
theorem condRV_comp_hom_eq {A : Type v} {B : Type w} {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → A) (T : Ω → B) (a : A) (ha : a ∈ rvSupp Ω S) :
    condRV (ha := by rwa [rvSupp_comp_hom]) (T ∘ q) = condRV (ha := ha) T ∘ q.cond S a ha := by
  rfl

/-- Conditioned distributions are invariant under sample space morphisms. -/
theorem rvDist_condRV_comp_hom {A : Type v} {B : Type w} {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → A) (T : Ω → B) (a : A) (ha : a ∈ rvSupp Ω S) :
    rvDist (condSampleSpace Ω' (S ∘ q) a (by rwa [rvSupp_comp_hom]))
        (condRV (ha := by rwa [rvSupp_comp_hom]) (T ∘ q)) =
      rvDist (condSampleSpace Ω S a ha) (condRV (ha := ha) T) := by
  have hcomp : condRV (ha := by rwa [rvSupp_comp_hom]) (T ∘ q) =
      condRV (ha := ha) T ∘ q.cond S a ha := rfl
  rw [hcomp, rvDist_comp_hom]

/-- Support characterization for a conditioned random variable. -/
theorem mem_rvSupp_condRV_iff {A : Type v} {B : Type w} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (a : A) (ha : a ∈ rvSupp Ω S) (b : B) :
    b ∈ rvSupp (condSampleSpace Ω S a ha) (condRV (ha := ha) T) ↔
      (a, b) ∈ rvSupp Ω (fun ω ↦ (S ω, T ω)) := by
  simp only [mem_rvSupp_iff, condRV]
  constructor
  · rintro ⟨⟨ω, hS⟩, hT⟩
    exact ⟨ω, Prod.ext hS hT⟩
  · rintro ⟨ω, h⟩
    have hS : S ω = a := congr_arg Prod.fst h
    have hT : T ω = b := congr_arg Prod.snd h
    exact ⟨⟨ω, hS⟩, hT⟩

private theorem ennreal_div_div_div_cancel {x y z : ℝ≥0∞} (hz0 : z ≠ 0) (hzTop : z ≠ ⊤) :
    (x / z) / (y / z) = x / y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hz0))
      (Or.inr (ENNReal.inv_ne_zero.mpr hzTop)),
    inv_inv, mul_assoc, mul_left_comm z⁻¹ y⁻¹ z, ENNReal.inv_mul_cancel hz0 hzTop, mul_one]

/-- Iterated conditioning equals joint conditioning (Section 6, proof of Theorem 1). -/
theorem rvDist_iterated_cond {A : Type v} {B : Type w} {C : Type*} (Ω : SampleSpace.{u})
    (R : Ω → C) (S : Ω → A) (T : Ω → B)
    (c : C) (hc : c ∈ rvSupp Ω R)
    (a : A) (ha : a ∈ rvSupp (condSampleSpace Ω R c hc) (condRV (ha := hc) S)) :
    rvDist
      (condSampleSpace (condSampleSpace Ω R c hc) (condRV (ha := hc) S) a ha)
      (condRV (ha := ha) (condRV (ha := hc) T)) =
    rvDist
      (condSampleSpace Ω (fun ω ↦ (S ω, R ω)) (a, c)
        (by
          have h := (mem_rvSupp_condRV_iff Ω R S c hc a).mp ha
          rw [mem_rvSupp_iff] at h ⊢
          obtain ⟨ω, hω⟩ := h
          exact ⟨ω, Prod.ext (congr_arg Prod.snd hω) (congr_arg Prod.fst hω)⟩))
      (condRV T) := by
  classical
  have hac : (a, c) ∈ rvSupp Ω (fun ω ↦ (S ω, R ω)) := by
    have h := (mem_rvSupp_condRV_iff Ω R S c hc a).mp ha
    rw [mem_rvSupp_iff] at h ⊢
    obtain ⟨ω, hω⟩ := h
    exact ⟨ω, Prod.ext (congr_arg Prod.snd hω) (congr_arg Prod.fst hω)⟩
  ext b
  rw [rvDist_condRV, rvDist_condRV, rvDist_condRV]
  have hnum : rvDist (condSampleSpace Ω R c hc)
      (fun ω ↦ (condRV (ha := hc) S ω, condRV (ha := hc) T ω)) (a, b) =
      rvDist Ω (fun ω ↦ ((S ω, R ω), T ω)) ((a, c), b) / rvDist Ω R c := by
    have h := rvDist_condRV Ω R (fun ω ↦ (S ω, T ω)) c hc (a, b)
    have hpairEq : (fun ω : condSampleSpace Ω R c hc ↦
        (condRV (ha := hc) S ω, condRV (ha := hc) T ω)) =
        condRV (ha := hc) (fun ω ↦ (S ω, T ω)) := rfl
    rw [hpairEq, h]
    congr 1
    simp only [rvDist_apply, Prod.mk.injEq]
    congr 1
    ext ω
    by_cases h1 : c = R ω <;> by_cases h2 : a = S ω <;> by_cases h3 : b = T ω <;>
      simp [h1, h2, h3]
  have hden : rvDist Ω (fun ω ↦ (R ω, S ω)) (c, a) = rvDist Ω (fun ω ↦ (S ω, R ω)) (a, c) := by
    simp only [rvDist_apply, Prod.mk.injEq, and_comm]
  rw [hnum, hden]
  exact ennreal_div_div_div_cancel ((PMF.mem_support_iff _ _).mp hc) (PMF.apply_ne_top _ _)

/-- Conditioning on `(S, f ∘ S) = (a, f a)` is identical to conditioning on `S = a`. -/
theorem rvDist_condRV_pair_comp {A : Type v} {B : Type w} {C : Type*} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (f : A → C) (a : A) (ha : a ∈ rvSupp Ω S) :
    rvDist
      (condSampleSpace Ω (fun ω ↦ (S ω, f (S ω))) (a, f a)
        (by
          rw [mem_rvSupp_iff] at ha ⊢
          obtain ⟨ω, hω⟩ := ha
          exact ⟨ω, by simp [hω]⟩))
      (condRV T) =
    rvDist (condSampleSpace Ω S a ha) (condRV (ha := ha) T) := by
  classical
  ext b
  rw [rvDist_condRV, rvDist_condRV]
  have h1 : rvDist Ω (fun ω ↦ ((S ω, f (S ω)), T ω)) ((a, f a), b) =
      rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) := by
    simp only [rvDist_apply, Prod.mk.injEq]
    congr 1
    ext ω
    by_cases h : a = S ω <;> simp [h]
  have h2 : rvDist Ω (fun ω ↦ (S ω, f (S ω))) (a, f a) = rvDist Ω S a := by
    simp only [rvDist_apply, Prod.mk.injEq]
    congr 1
    ext ω
    by_cases h : a = S ω <;> simp [h]
  rw [h1, h2]

/-- Equation (2) (`independence-via-conditioning`): `S ⊥⊥ T` iff all conditioned distributions
`p_{S_{|T=b}}` agree over `b ∈ Supp(T)`. -/
theorem indep_iff_cond_eq {A : Type v} {B : Type w} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) :
    Indep Ω S T ↔
      ∀ (b : B) (hb : b ∈ rvSupp Ω T) (b' : B) (hb' : b' ∈ rvSupp Ω T),
        rvDist (condSampleSpace Ω T b hb) (condRV (ha := hb) S) =
          rvDist (condSampleSpace Ω T b' hb') (condRV (ha := hb') S) := by
  constructor
  · intro h b hb b' hb'
    ext a
    rw [rvDist_condRV, rvDist_condRV, h.symm b a, h.symm b' a]
    have hcancel : ∀ x : B, x ∈ rvSupp Ω T →
        rvDist Ω T x * rvDist Ω S a / rvDist Ω T x = rvDist Ω S a := by
      intro x hx
      rw [mul_comm, mul_div_assoc,
        ENNReal.div_self ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _), mul_one]
    rw [hcancel b hb, hcancel b' hb']
  · intro h
    obtain ⟨b₀, hb₀⟩ := rvSupp_nonempty Ω T
    set μ : PMF A := rvDist (condSampleSpace Ω T b₀ hb₀) (condRV (ha := hb₀) S)
    have hjoint : ∀ a b, rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) = μ a * rvDist Ω T b := by
      intro a b
      by_cases hb : b ∈ rvSupp Ω T
      · have heq := congr_fun (congr_arg DFunLike.coe (h b hb b₀ hb₀)) a
        rw [rvDist_condRV] at heq
        have hswap : rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) =
            rvDist Ω (fun ω ↦ (T ω, S ω)) (b, a) := by
          classical
          simp only [rvDist_apply, Prod.mk.injEq, and_comm]
        rw [hswap, ← heq]
        exact (ENNReal.div_mul_cancel ((PMF.mem_support_iff _ _).mp hb)
          (PMF.apply_ne_top _ _)).symm
      · have hTb : rvDist Ω T b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
        have hST : rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) = 0 := by
          classical
          rw [rvDist_apply]
          apply tsum_eq_zero_iff.mpr
          intro ω
          split_ifs with heq
          · exfalso
            have : b ∈ rvSupp Ω T := (mem_rvSupp_iff Ω T b).mpr ⟨ω, (Prod.mk.inj heq).2.symm⟩
            exact hb this
          · rfl
        rw [hST, hTb, mul_zero]
    have hmarg : ∀ a, rvDist Ω S a = μ a := by
      intro a
      have hsum : rvDist Ω S a = ∑' b : B, rvDist Ω (fun ω ↦ (S ω, T ω)) (a, b) := by
        have hfst : (rvDist Ω (fun ω ↦ (S ω, T ω))).map Prod.fst = rvDist Ω S := by
          rw [rvDist, PMF.map_comp]
          rfl
        rw [← hfst]
        exact Cslib.Probability.PMF.map_fst_apply (rvDist Ω (fun ω ↦ (S ω, T ω))) a
      rw [hsum]
      simp_rw [hjoint a]
      rw [ENNReal.tsum_mul_left, (rvDist Ω T).tsum_coe, mul_one]
    intro a b
    rw [hjoint a b, hmarg a]

/-- Equation (3) (`cond-indep-def`): conditional independence `S ⊥⊥ T | U`. -/
def CondIndep {A : Type v} {B : Type w} {C : Type*} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (U : Ω → C) : Prop :=
  ∀ (c : C) (hc : c ∈ rvSupp Ω U),
    Indep (condSampleSpace Ω U c hc) (condRV (ha := hc) S) (condRV (ha := hc) T)

/-- Characterization of conditional independence `S ⊥⊥ T | U`. -/
theorem condIndep_iff {A : Type v} {B : Type w} {C : Type*} (Ω : SampleSpace.{u})
    (S : Ω → A) (T : Ω → B) (U : Ω → C) :
    CondIndep Ω S T U ↔
      ∀ (c : C) (hc : c ∈ rvSupp Ω U),
        Indep (condSampleSpace Ω U c hc) (condRV (ha := hc) S) (condRV (ha := hc) T) :=
  Iff.rfl

namespace CondIndep

/-- Conditional independence is symmetric in the first two arguments. -/
theorem symm {A : Type v} {B : Type w} {C : Type*} {Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} {U : Ω → C} (h : CondIndep Ω S T U) :
    CondIndep Ω T S U :=
  fun c hc ↦ (h c hc).symm

/-- Post-composing the middle variable preserves conditional independence. -/
theorem comp_right {A : Type v} {B : Type w} {C : Type*} {D : Type*} {Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} {U : Ω → C} (h : CondIndep Ω S T U) (f : B → D) :
    CondIndep Ω S (f ∘ T) U :=
  fun c hc ↦ (h c hc).comp_right f

end CondIndep

/-- Equation (4) (`cond-indep-rule`): if `S ⊥⊥ T | U` and `S ⊥⊥ U`, then `S ⊥⊥ (T, U)`. -/
theorem indep_pair_of_condIndep {A : Type v} {B : Type w} {C : Type*} {Ω : SampleSpace.{u}}
    {S : Ω → A} {T : Ω → B} {U : Ω → C}
    (hcond : CondIndep Ω S T U) (hind : Indep Ω S U) :
    Indep Ω S (fun ω ↦ (T ω, U ω)) := by
  intro a ⟨b, c⟩
  by_cases hc : c ∈ rvSupp Ω U
  · have hUc0 : rvDist Ω U c ≠ 0 := (PMF.mem_support_iff _ _).mp hc
    have hUcTop : rvDist Ω U c ≠ ⊤ := PMF.apply_ne_top _ _
    have hcInd := hcond c hc a b
    have hLHS : rvDist Ω (fun ω ↦ (S ω, (T ω, U ω))) (a, (b, c)) =
        rvDist (condSampleSpace Ω U c hc)
          (fun ω ↦ (condRV (ha := hc) S ω, condRV (ha := hc) T ω)) (a, b) * rvDist Ω U c := by
      have h := rvDist_condRV Ω U (fun ω ↦ (S ω, T ω)) c hc (a, b)
      have hre : rvDist Ω (fun ω ↦ (U ω, (S ω, T ω))) (c, (a, b)) =
          rvDist Ω (fun ω ↦ (S ω, (T ω, U ω))) (a, (b, c)) := by
        classical
        simp only [rvDist_apply, Prod.mk.injEq]
        congr 1
        ext ω
        by_cases h1 : c = U ω <;> by_cases h2 : a = S ω <;> by_cases h3 : b = T ω <;>
          simp [h1, h2, h3]
      have hpairEq : (fun ω : condSampleSpace Ω U c hc ↦
          (condRV (ha := hc) S ω, condRV (ha := hc) T ω)) =
          condRV (ha := hc) (fun ω ↦ (S ω, T ω)) := rfl
      rw [hpairEq, h, hre, ENNReal.div_mul_cancel hUc0 hUcTop]
    have hS : rvDist (condSampleSpace Ω U c hc) (condRV (ha := hc) S) a = rvDist Ω S a := by
      rw [rvDist_condRV, hind.symm c a, mul_comm, mul_div_assoc,
        ENNReal.div_self hUc0 hUcTop, mul_one]
    have hTU : rvDist (condSampleSpace Ω U c hc) (condRV (ha := hc) T) b * rvDist Ω U c =
        rvDist Ω (fun ω ↦ (T ω, U ω)) (b, c) := by
      rw [rvDist_condRV, ENNReal.div_mul_cancel hUc0 hUcTop]
      classical
      simp only [rvDist_apply, Prod.mk.injEq, and_comm]
    rw [hLHS, hcInd, hS, mul_assoc, hTU]
  · have hTU0 : rvDist Ω (fun ω ↦ (T ω, U ω)) (b, c) = 0 := by
      classical
      rw [rvDist_apply]
      apply tsum_eq_zero_iff.mpr
      intro ω
      split_ifs with heq
      · exfalso
        exact hc ((mem_rvSupp_iff Ω U c).mpr ⟨ω, (Prod.mk.inj heq).2.symm⟩)
      · rfl
    have hSTU0 : rvDist Ω (fun ω ↦ (S ω, (T ω, U ω))) (a, (b, c)) = 0 := by
      classical
      rw [rvDist_apply]
      apply tsum_eq_zero_iff.mpr
      intro ω
      split_ifs with heq
      · exfalso
        exact hc ((mem_rvSupp_iff Ω U c).mpr ⟨ω, (Prod.mk.inj (Prod.mk.inj heq).2).2.symm⟩)
      · rfl
    rw [hSTU0, hTU0, mul_zero]

/-! ### Partial states, restriction, updates, and masking -/

/-- A program state is a finite partial function `Var ⇀ ℤ` (Section 2). -/
structure State (Var : Type u) : Type u where
  /-- The underlying partial function mapping variables to optional integer values. -/
  toFun : Var → Option ℤ
  /-- The domain of defined variables is finite. -/
  finite_dom : {x : Var | (toFun x).isSome}.Finite

instance {Var : Type u} : FunLike (State Var) Var (Option ℤ) where
  coe := State.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

namespace State

variable {Var : Type u}

/-- Extensionality for states via pointwise lookup. -/
@[ext]
theorem ext {σ₁ σ₂ : State Var} (h : ∀ x : Var, σ₁ x = σ₂ x) : σ₁ = σ₂ :=
  DFunLike.ext σ₁ σ₂ h

/-- The domain `Dom(σ) := {X ∈ Var | σ(X)↓}` of defined variables in state `σ`. -/
def dom (σ : State Var) : Set Var :=
  {x : Var | (σ x).isSome}

/-- The domain of any state is finite. -/
theorem finite_dom_eq (σ : State Var) : σ.dom.Finite :=
  σ.finite_dom

/-- Membership in `σ.dom`. -/
theorem mem_dom_iff (σ : State Var) (x : Var) : x ∈ σ.dom ↔ (σ x).isSome :=
  Iff.rfl

/-- Membership in `σ.dom` as existence of an integer value. -/
theorem mem_dom_iff_exists (σ : State Var) (x : Var) : x ∈ σ.dom ↔ ∃ n : ℤ, σ x = some n := by
  simp [dom, Option.isSome_iff_exists]

/-- The empty state with empty domain. -/
def empty : State Var where
  toFun _ := none
  finite_dom := by simp

instance : EmptyCollection (State Var) :=
  ⟨State.empty⟩

instance : Inhabited (State Var) :=
  ⟨∅⟩

@[simp]
theorem empty_apply (x : Var) : (∅ : State Var) x = none := by
  rfl

@[simp]
theorem dom_empty : (∅ : State Var).dom = ∅ := by
  ext x
  simp [dom]

/-- The extension partial order `σ ⊑ σ'` on states (Equation 4 / `eqn:state-order`). -/
instance : PartialOrder (State Var) where
  le σ σ' := ∀ x : Var, x ∈ σ.dom → σ' x = σ x
  le_refl _ _ _ := rfl
  le_trans σ₁ σ₂ σ₃ h₁₂ h₂₃ x hx := by
    have h1 := h₁₂ x hx
    have hx₂ : x ∈ σ₂.dom := by
      rw [mem_dom_iff, h1]
      exact hx
    rw [h₂₃ x hx₂, h1]
  le_antisymm σ₁ σ₂ h₁₂ h₂₁ := by
    refine State.ext fun x ↦ ?_
    cases h : σ₁ x with
    | none =>
      cases h' : σ₂ x with
      | none => rfl
      | some n =>
        have hx : x ∈ σ₂.dom := by simp [dom, h']
        have := h₂₁ x hx
        rw [h, h'] at this
        cases this
    | some n =>
      have hx : x ∈ σ₁.dom := by simp [dom, h]
      rw [← h, (h₁₂ x hx).symm]

/-- Characterization of the state order `σ ≤ σ'`. -/
theorem le_iff (σ σ' : State Var) :
    σ ≤ σ' ↔ ∀ x : Var, x ∈ σ.dom → σ' x = σ x :=
  Iff.rfl

/-- Alternative value-based characterization of `σ ≤ σ'`. -/
theorem le_iff_some (σ σ' : State Var) :
    σ ≤ σ' ↔ ∀ (x : Var) (n : ℤ), σ x = some n → σ' x = some n := by
  constructor
  · intro h x n hx
    rw [h x (by simp [dom, hx]), hx]
  · intro h x hx
    obtain ⟨n, hn⟩ := (mem_dom_iff_exists σ x).mp hx
    rw [hn, h x n hn]

/-- If `σ ≤ σ'`, then `Dom(σ) ⊆ Dom(σ')`. -/
theorem dom_subset_of_le {σ σ' : State Var} (h : σ ≤ σ') : σ.dom ⊆ σ'.dom := by
  intro x hx
  rw [mem_dom_iff, h x hx]
  exact hx

/-- Every state extends the empty state. -/
theorem empty_le (σ : State Var) : (∅ : State Var) ≤ σ := by
  intro x hx
  simp at hx

/-- Restriction `σ|_V` of a state `σ` to a variable set `V ⊆ Var` (Equation 5 /
`eqn:state-restriction`). -/
noncomputable def restrict (σ : State Var) (V : Set Var) : State Var where
  toFun x := by classical exact if x ∈ V then σ x else none
  finite_dom := by
    classical
    refine σ.finite_dom.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_cases hV : x ∈ V
    · change (σ x).isSome = true
      simpa [hV] using hx
    · simp [hV] at hx

@[simp]
theorem restrict_apply_of_mem (σ : State Var) {V : Set Var} {x : Var} (hx : x ∈ V) :
    σ.restrict V x = σ x := by
  classical
  change (if x ∈ V then σ x else none) = σ x
  simp only [hx, ite_true]

@[simp]
theorem restrict_apply_of_notMem (σ : State Var) {V : Set Var} {x : Var} (hx : x ∉ V) :
    σ.restrict V x = none := by
  classical
  change (if x ∈ V then σ x else none) = none
  simp only [hx, ite_false]

/-- Domain of a restricted state. -/
theorem dom_restrict (σ : State Var) (V : Set Var) : (σ.restrict V).dom = V ∩ σ.dom := by
  ext x
  by_cases hV : x ∈ V
  · simp [dom, hV]
  · simp [dom, hV]

/-- Restricting a state produces a smaller state in the extension order. -/
theorem restrict_le (σ : State Var) (V : Set Var) : σ.restrict V ≤ σ := by
  intro x hx
  have hV : x ∈ V := ((dom_restrict σ V ▸ hx) : x ∈ V ∩ σ.dom).1
  rw [restrict_apply_of_mem σ hV]

/-- Iterated restriction intersects variable sets. -/
theorem restrict_restrict (σ : State Var) (U V : Set Var) :
    (σ.restrict U).restrict V = σ.restrict (V ∩ U) := by
  ext x
  by_cases hV : x ∈ V <;> by_cases hU : x ∈ U <;> simp [hV, hU]

/-- Iterated restriction to a subset collapses to the smaller subset. -/
theorem restrict_restrict_of_subset (σ : State Var) {U V : Set Var} (h : V ⊆ U) :
    (σ.restrict U).restrict V = σ.restrict V := by
  rw [restrict_restrict, Set.inter_eq_left.mpr h]

/-- Restriction to the empty set is the empty state. -/
@[simp]
theorem restrict_empty (σ : State Var) : σ.restrict ∅ = ∅ := by
  ext x
  simp

/-- A state `σ` is `V`-total if every variable in `V` is defined in `σ` (`V ⊆ Dom(σ)`). -/
def IsTotalOn (σ : State Var) (V : Set Var) : Prop :=
  V ⊆ σ.dom

/-- Characterization of `V`-totality as `V ⊆ Dom(σ)`. -/
theorem isTotalOn_iff_subset (σ : State Var) (V : Set Var) :
    σ.IsTotalOn V ↔ V ⊆ σ.dom :=
  Iff.rfl

/-- Elementwise characterization of `V`-totality. -/
theorem isTotalOn_iff (σ : State Var) (V : Set Var) :
    σ.IsTotalOn V ↔ ∀ x ∈ V, (σ x).isSome :=
  Iff.rfl

/-- If `σ` is `V`-total and `x ∈ V`, then `x ∈ σ.dom`. -/
theorem IsTotalOn.mem_dom {σ : State Var} {V : Set Var}
    (h : σ.IsTotalOn V) {x : Var} (hx : x ∈ V) : x ∈ σ.dom :=
  h hx

/-- If `σ` is `V`-total and `x ∈ V`, then `(σ x).isSome`. -/
theorem IsTotalOn.isSome {σ : State Var} {V : Set Var}
    (h : σ.IsTotalOn V) {x : Var} (hx : x ∈ V) : (σ x).isSome :=
  h hx

/-- Totality on a union splits into totality on each component. -/
theorem isTotalOn_union_iff (σ : State Var) (U V : Set Var) :
    σ.IsTotalOn (U ∪ V) ↔ σ.IsTotalOn U ∧ σ.IsTotalOn V :=
  Set.union_subset_iff

/-- Totality is preserved upward under `σ ≤ σ'`. -/
theorem IsTotalOn.mono_state {σ σ' : State Var} {V : Set Var}
    (h : σ.IsTotalOn V) (hle : σ ≤ σ') : σ'.IsTotalOn V :=
  h.trans (dom_subset_of_le hle)

/-- Totality is preserved downward on variable sets. -/
theorem IsTotalOn.mono_set {σ : State Var} {U V : Set Var}
    (h : σ.IsTotalOn U) (hsub : V ⊆ U) : σ.IsTotalOn V :=
  hsub.trans h

/-- A `V`-total state remains `V`-total after restricting to `V`. -/
theorem isTotalOn_restrict_self {σ : State Var} {V : Set Var} :
    (σ.restrict V).IsTotalOn V ↔ σ.IsTotalOn V := by
  simp [IsTotalOn, dom_restrict]

/-- If `σ` is `V`-total and `σ ≤ σ'`, then `σ|_V = σ'|_V`. -/
theorem restrict_eq_of_le_of_isTotalOn {σ σ' : State Var} {V : Set Var}
    (hle : σ ≤ σ') (htot : σ.IsTotalOn V) :
    σ.restrict V = σ'.restrict V := by
  refine State.ext fun x ↦ ?_
  by_cases hV : x ∈ V
  · rw [restrict_apply_of_mem _ hV, restrict_apply_of_mem _ hV]
    exact (hle x (htot hV)).symm
  · rw [restrict_apply_of_notMem _ hV, restrict_apply_of_notMem _ hV]

/-- Construct a state assigning `0` to every variable in a finite set `V` and undefined outside. -/
noncomputable def zeroOn (V : Set Var) (hV : V.Finite) : State Var where
  toFun x := by classical exact if x ∈ V then some 0 else none
  finite_dom := by
    classical
    convert hV using 1
    ext x
    by_cases hx : x ∈ V <;> simp [hx]

/-- Value of `zeroOn V hV` inside `V`. -/
@[simp]
theorem zeroOn_apply_of_mem (V : Set Var) (hV : V.Finite) {x : Var} (hx : x ∈ V) :
    zeroOn V hV x = some 0 := by
  classical
  change (if x ∈ V then some 0 else none) = some 0
  simp only [hx, ite_true]

/-- Value of `zeroOn V hV` outside `V`. -/
@[simp]
theorem zeroOn_apply_of_notMem (V : Set Var) (hV : V.Finite) {x : Var} (hx : x ∉ V) :
    zeroOn V hV x = none := by
  classical
  change (if x ∈ V then some 0 else none) = none
  simp only [hx, ite_false]

/-- The domain of `zeroOn V hV` is `V`. -/
@[simp]
theorem dom_zeroOn (V : Set Var) (hV : V.Finite) : (zeroOn V hV).dom = V := by
  ext x
  by_cases hx : x ∈ V
  · simp [dom, hx]
  · simp [dom, hx]

/-- State update `σ[X ↦ n]` (Section 3). -/
noncomputable def update (σ : State Var) (x : Var) (n : ℤ) : State Var where
  toFun y := by classical exact if y = x then some n else σ y
  finite_dom := by
    classical
    refine (σ.finite_dom.insert x).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hy ⊢
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      change (σ y).isSome = true
      simpa [hyx] using hy

@[simp]
theorem update_apply_self (σ : State Var) (x : Var) (n : ℤ) :
    (σ.update x n) x = some n := by
  classical
  change (if x = x then some n else σ x) = some n
  simp only [ite_true]

@[simp]
theorem update_apply_of_ne (σ : State Var) {x y : Var} (n : ℤ) (h : y ≠ x) :
    (σ.update x n) y = σ y := by
  classical
  change (if y = x then some n else σ y) = σ y
  simp only [h, ite_false]

/-- The domain of an updated state is `insert x σ.dom`. -/
theorem dom_update (σ : State Var) (x : Var) (n : ℤ) :
    (σ.update x n).dom = insert x σ.dom := by
  ext y
  by_cases hy : y = x <;> simp [dom, hy]

/-- State masking `⟨σ⟩ σ'` overriding `σ` wherever `σ'` is defined (Section 6). -/
def mask (σ σ' : State Var) : State Var where
  toFun x := match σ' x with
    | some n => some n
    | none => σ x
  finite_dom := by
    refine (σ'.finite_dom.union σ.finite_dom).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    cases h' : σ' x with
    | some n =>
      left
      change (σ' x).isSome = true
      simp [h']
    | none =>
      right
      change (σ x).isSome = true
      simpa [h'] using hx

/-- Masking evaluates to `σ' x` whenever `x ∈ Dom(σ')`. -/
theorem mask_apply_of_mem_dom (σ σ' : State Var) {x : Var} (hx : x ∈ σ'.dom) :
    (σ.mask σ') x = σ' x := by
  obtain ⟨n, hn⟩ := (mem_dom_iff_exists σ' x).mp hx
  change (match σ' x with | some v => some v | none => σ x) = σ' x
  rw [hn]

/-- Masking falls back to `σ x` whenever `x ∉ Dom(σ')`. -/
theorem mask_apply_of_notMem_dom (σ σ' : State Var) {x : Var} (hx : x ∉ σ'.dom) :
    (σ.mask σ') x = σ x := by
  have hnone : σ' x = none := Option.not_isSome_iff_eq_none.mp hx
  change (match σ' x with | some v => some v | none => σ x) = σ x
  rw [hnone]

/-- `σ' ⊑ ⟨σ⟩ σ'` (Section 6). -/
theorem le_mask (σ σ' : State Var) : σ' ≤ σ.mask σ' :=
  fun _ hx ↦ mask_apply_of_mem_dom σ σ' hx

/-- Equation (15) (`equation:masking`): if `σ' ⊑ σ`, then `⟨σ⟩ σ' = σ`. -/
theorem mask_eq_of_le {σ σ' : State Var} (h : σ' ≤ σ) : σ.mask σ' = σ := by
  ext x
  by_cases hx : x ∈ σ'.dom
  · rw [mask_apply_of_mem_dom σ σ' hx, h x hx]
  · rw [mask_apply_of_notMem_dom σ σ' hx]

/-- Masking commutes with updating a variable on the right. -/
theorem mask_update (σ σ' : State Var) (x : Var) (n : ℤ) :
    σ.mask (σ'.update x n) = (σ.mask σ').update x n := by
  ext y
  by_cases hy : y = x
  · subst hy
    rw [mask_apply_of_mem_dom σ (σ'.update y n) (by simp [dom_update]),
      update_apply_self, update_apply_self]
  · rw [update_apply_of_ne _ n hy]
    by_cases hdom : y ∈ σ'.dom
    · have hdom' : y ∈ (σ'.update x n).dom := by simp [dom_update, hdom]
      rw [mask_apply_of_mem_dom σ _ hdom', update_apply_of_ne _ n hy,
        mask_apply_of_mem_dom σ _ hdom]
    · have hdom' : y ∉ (σ'.update x n).dom := by simp [dom_update, hy, hdom]
      rw [mask_apply_of_notMem_dom σ _ hdom', mask_apply_of_notMem_dom σ _ hdom]

/-- If `τ` is `V`-total, masking `τ` on the left does not alter its restriction to `V`. -/
theorem restrict_mask_eq_of_isTotalOn (σ τ : State Var) {V : Set Var} (htot : τ.IsTotalOn V) :
    (σ.mask τ).restrict V = τ.restrict V :=
  (restrict_eq_of_le_of_isTotalOn (le_mask σ τ) htot).symm

end State

/-! ### Random states: totality, restriction, and projection -/

namespace RandomState

variable {Var : Type u}

/-- A random state `S : Ω → State Var` is `V`-total if `Pr[S is V-total] = 1` (Section 2). -/
def IsTotalOn (Ω : SampleSpace.{u}) (S : Ω → State Var) (V : Set Var) : Prop :=
  eventProb Ω (fun ω ↦ (S ω).IsTotalOn V) = 1

/-- Equivalent pointwise characterization of `V`-totality (by full support of `Ω`). -/
theorem isTotalOn_iff_forall (Ω : SampleSpace.{u}) (S : Ω → State Var) (V : Set Var) :
    IsTotalOn Ω S V ↔ ∀ ω : Ω, (S ω).IsTotalOn V :=
  eventProb_eq_one_iff Ω _

/-- `V`-totality on a union splits into totality on each component. -/
theorem isTotalOn_union_iff (Ω : SampleSpace.{u}) (S : Ω → State Var) (U V : Set Var) :
    IsTotalOn Ω S (U ∪ V) ↔ IsTotalOn Ω S U ∧ IsTotalOn Ω S V := by
  simp only [isTotalOn_iff_forall, State.isTotalOn_union_iff, forall_and]

/-- `V`-totality is invariant under sample space morphisms. -/
theorem isTotalOn_comp_hom {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω)
    (S : Ω → State Var) (V : Set Var) :
    IsTotalOn Ω' (S ∘ q) V ↔ IsTotalOn Ω S V := by
  rw [IsTotalOn, IsTotalOn]
  change eventProb Ω' (fun ω' ↦ (S (q ω')).IsTotalOn V) = 1 ↔ _
  rw [eventProb_comp_hom q (fun ω ↦ (S ω).IsTotalOn V)]

/-- Pointwise restriction `S|_V` of a random state `S` to `V ⊆ Var` (Section 2). -/
noncomputable def restrict {Ω : SampleSpace.{u}} (S : Ω → State Var) (V : Set Var) :
    Ω → State Var :=
  fun ω ↦ (S ω).restrict V

/-- Pointwise evaluation of `RandomState.restrict`. -/
theorem restrict_apply {Ω : SampleSpace.{u}} (S : Ω → State Var) (V : Set Var) (ω : Ω) :
    restrict S V ω = (S ω).restrict V := by
  rfl

/-- `RandomState.restrict S V` equals `(fun σ ↦ σ.restrict V) ∘ S`. -/
theorem restrict_eq_comp {Ω : SampleSpace.{u}} (S : Ω → State Var) (V : Set Var) :
    restrict S V = (fun σ : State Var ↦ σ.restrict V) ∘ S := by
  rfl

/-- Restriction of a random state is pointwise `≤` the original random state. -/
theorem restrict_le {Ω : SampleSpace.{u}} (S : Ω → State Var) (V : Set Var) (ω : Ω) :
    restrict S V ω ≤ S ω :=
  State.restrict_le (S ω) V

/-- Restriction commutes with precomposition by a sample space morphism. -/
theorem restrict_comp_hom {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω)
    (S : Ω → State Var) (V : Set Var) :
    restrict (S ∘ q) V = restrict S V ∘ q := by
  rfl

/-- Iterated restriction of a random state to a subset collapses to the smaller subset. -/
theorem restrict_restrict_of_subset {Ω : SampleSpace.{u}} (S : Ω → State Var)
    {U V : Set Var} (h : V ⊆ U) :
    restrict (restrict S U) V = restrict S V := by
  funext ω
  exact State.restrict_restrict_of_subset (S ω) h

/-- Restriction preserves `V`-totality. -/
theorem isTotalOn_restrict_self (Ω : SampleSpace.{u}) (S : Ω → State Var) (V : Set Var) :
    IsTotalOn Ω (restrict S V) V ↔ IsTotalOn Ω S V := by
  simp only [isTotalOn_iff_forall, restrict, State.isTotalOn_restrict_self]

/-- Variable projection `S^X : Ω → ℤ` for an `{X}`-total random state (Equation 6 /
`eqn:Sigma-X`). -/
def projectVar {Ω : SampleSpace.{u}} (S : Ω → State Var) (x : Var)
    (htot : IsTotalOn Ω S {x}) : Ω → ℤ :=
  fun ω ↦ (S ω x).get ((isTotalOn_iff_forall Ω S {x}).mp htot ω rfl)

/-- `S ω x = some (projectVar S x htot ω)`. -/
theorem apply_eq_some_projectVar {Ω : SampleSpace.{u}} (S : Ω → State Var) (x : Var)
    (htot : IsTotalOn Ω S {x}) (ω : Ω) :
    S ω x = some (projectVar S x htot ω) :=
  (Option.some_get _).symm

end RandomState

end Papers.arxiv_2506_01626

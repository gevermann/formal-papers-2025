module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heorhii Zhylinskyi, "Random braids and
   random walks on finite groups", arXiv:2507.21999v1, https://arxiv.org/abs/2507.21999v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

/-!
# Shared Definitions for Random Braids and Random Walks on Finite Groups

This module defines the shared mathematical objects used across the formalization of
H. M. Zhylinskyi, *Random braids and random walks on finite groups* (`arXiv:2507.21999`):

* `GroupPresentation`: a finite (or arbitrary) group `G` equipped with a presentation
  `G ≃* PresentedGroup R`, its generating map `gen`, word evaluation `evalWord`, word length
  `wordLength`, relator parity predicates `HasOddRelator` and `AllEvenRelators`, and Cayley
  adjacency `cayleyAdj`.
* `IsCayleyWalkMatrix`, `rwKernel`, and `rwMeasure`: doubly stochastic transition matrices
  supported on the Cayley edges of a presentation, bridged to canonical `TauCeti` Markov chains
  (`TauCeti.Probability.markovChainLaw`).
* `simpleRandomWalkMatrix`: a concrete non-vacuity witness showing that every finite presented
  group with a finite nonempty generator set admits a doubly stochastic Cayley walk matrix.
* `coxeterPresentation`, `braidLift`, and `artinWordLength`: the presentation of a Coxeter
  system, the Matsumoto reduced-word lift `W → ArtinGroup M`, and length preservation
  `artinWordLength M (braidLift cs w) = cs.length w`.
-/

namespace Papers.arxiv_2507_21999

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

/-! ## Group presentations, word length, and relator parity -/

/-- A presentation of a group `G` by generators `S` and relators `R ⊆ FreeGroup S`, modeled as
a group isomorphism `G ≃* PresentedGroup R` (mirroring `CoxeterSystem`). -/
structure GroupPresentation {S : Type*} (R : Set (FreeGroup S)) (G : Type*) [Group G] where
  /-- The group isomorphism between `G` and `PresentedGroup R`. -/
  mulEquiv : G ≃* PresentedGroup R

/-- The canonical presentation of `PresentedGroup R` itself. -/
def presentedGroupPresentation {S : Type*} (R : Set (FreeGroup S)) :
    GroupPresentation R (PresentedGroup R) :=
  ⟨MulEquiv.refl _⟩

namespace GroupPresentation

variable {S : Type*} {R : Set (FreeGroup S)} {G : Type*} [Group G]

/-- Transport a presentation along a group isomorphism. -/
def map {H : Type*} [Group H] (gp : GroupPresentation R G) (e : G ≃* H) :
    GroupPresentation R H :=
  ⟨e.symm.trans gp.mulEquiv⟩

/-- The canonical surjection `FreeGroup S →* G` associated to a presentation. -/
def freeHom (gp : GroupPresentation R G) : FreeGroup S →* G :=
  gp.mulEquiv.symm.toMonoidHom.comp (PresentedGroup.mk R)

/-- The image of a generator `s : S` in `G`. -/
def gen (gp : GroupPresentation R G) (s : S) : G :=
  gp.freeHom (FreeGroup.of s)

/-- Evaluate a signed generator word `L : List (S × Bool)` in `G`. -/
def evalWord (gp : GroupPresentation R G) (L : List (S × Bool)) : G :=
  gp.freeHom (FreeGroup.mk L)

lemma freeHom_def (gp : GroupPresentation R G) :
    gp.freeHom = gp.mulEquiv.symm.toMonoidHom.comp (PresentedGroup.mk R) := by
  rfl

@[simp]
lemma freeHom_apply (gp : GroupPresentation R G) (w : FreeGroup S) :
    gp.freeHom w = gp.mulEquiv.symm (PresentedGroup.mk R w) := by
  rfl

lemma freeHom_surjective (gp : GroupPresentation R G) : Function.Surjective gp.freeHom :=
  gp.mulEquiv.symm.surjective.comp (PresentedGroup.mk_surjective R)

lemma gen_def (gp : GroupPresentation R G) (s : S) :
    gp.gen s = gp.freeHom (FreeGroup.of s) := by
  rfl

lemma evalWord_def (gp : GroupPresentation R G) (L : List (S × Bool)) :
    gp.evalWord L = gp.freeHom (FreeGroup.mk L) := by
  rfl

@[simp]
lemma evalWord_nil (gp : GroupPresentation R G) : gp.evalWord [] = 1 := by
  simp [evalWord_def, ← FreeGroup.one_eq_mk]

@[simp]
lemma evalWord_append (gp : GroupPresentation R G) (L₁ L₂ : List (S × Bool)) :
    gp.evalWord (L₁ ++ L₂) = gp.evalWord L₁ * gp.evalWord L₂ := by
  simp [evalWord_def, ← FreeGroup.mul_mk]

@[simp]
lemma evalWord_cons_true (gp : GroupPresentation R G) (s : S) (L : List (S × Bool)) :
    gp.evalWord ((s, true) :: L) = gp.gen s * gp.evalWord L := by
  have h := gp.evalWord_append [(s, true)] L
  simpa [evalWord_def, gen_def, FreeGroup.of] using h

@[simp]
lemma evalWord_cons_false (gp : GroupPresentation R G) (s : S) (L : List (S × Bool)) :
    gp.evalWord ((s, false) :: L) = (gp.gen s)⁻¹ * gp.evalWord L := by
  have h := gp.evalWord_append [(s, false)] L
  have hinv : gp.evalWord [(s, false)] = (gp.gen s)⁻¹ := by
    rw [evalWord_def, gen_def, ← map_inv]
    rfl
  simpa [hinv] using h

@[simp]
lemma evalWord_invRev (gp : GroupPresentation R G) (L : List (S × Bool)) :
    gp.evalWord (FreeGroup.invRev L) = (gp.evalWord L)⁻¹ := by
  rw [evalWord_def, evalWord_def, ← map_inv]
  rfl

lemma evalWord_surjective (gp : GroupPresentation R G) : Function.Surjective gp.evalWord := by
  intro g
  obtain ⟨w, rfl⟩ := gp.freeHom_surjective g
  refine Quot.inductionOn w (fun L => ⟨L, rfl⟩)

lemma evalWord_map {H : Type*} [Group H] (gp : GroupPresentation R G) (e : G ≃* H)
    (L : List (S × Bool)) : (gp.map e).evalWord L = e (gp.evalWord L) := by
  rfl

lemma gen_map {H : Type*} [Group H] (gp : GroupPresentation R G) (e : G ≃* H) (s : S) :
    (gp.map e).gen s = e (gp.gen s) := by
  rfl

/-- The word length `ℓ_G(g)` with respect to the presentation `gp`: the minimum length of a word
in `S ∪ S⁻¹` representing `g`. -/
noncomputable def wordLength (gp : GroupPresentation R G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ L : List (S × Bool), L.length = n ∧ gp.evalWord L = g}

lemma wordLength_def (gp : GroupPresentation R G) (g : G) :
    gp.wordLength g = sInf {n : ℕ | ∃ L : List (S × Bool), L.length = n ∧ gp.evalWord L = g} := by
  rfl

lemma exists_word_of_wordLength (gp : GroupPresentation R G) (g : G) :
    ∃ L : List (S × Bool), L.length = gp.wordLength g ∧ gp.evalWord L = g := by
  obtain ⟨L₀, hL₀⟩ := gp.evalWord_surjective g
  exact Nat.sInf_mem (s := {n : ℕ | ∃ L : List (S × Bool), L.length = n ∧ gp.evalWord L = g})
    ⟨L₀.length, L₀, rfl, hL₀⟩

lemma wordLength_le_of_evalWord (gp : GroupPresentation R G) {L : List (S × Bool)} {g : G}
    (hL : gp.evalWord L = g) : gp.wordLength g ≤ L.length :=
  Nat.sInf_le ⟨L, rfl, hL⟩

@[simp]
lemma wordLength_one (gp : GroupPresentation R G) : gp.wordLength 1 = 0 :=
  Nat.eq_zero_of_le_zero (gp.wordLength_le_of_evalWord gp.evalWord_nil)

@[simp]
lemma wordLength_eq_zero_iff (gp : GroupPresentation R G) {g : G} :
    gp.wordLength g = 0 ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨L, hlen, heval⟩ := gp.exists_word_of_wordLength g
    rw [h] at hlen
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simpa using heval.symm
  · rintro rfl
    exact gp.wordLength_one

lemma wordLength_inv (gp : GroupPresentation R G) (g : G) :
    gp.wordLength g⁻¹ = gp.wordLength g := by
  have hle : ∀ x : G, gp.wordLength x⁻¹ ≤ gp.wordLength x := by
    intro x
    obtain ⟨L, hlen, heval⟩ := gp.exists_word_of_wordLength x
    calc gp.wordLength x⁻¹
        ≤ (FreeGroup.invRev L).length := by
          apply gp.wordLength_le_of_evalWord
          rw [gp.evalWord_invRev, heval]
      _ = L.length := by simp [FreeGroup.invRev]
      _ = gp.wordLength x := hlen
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

lemma wordLength_mul_le (gp : GroupPresentation R G) (g₁ g₂ : G) :
    gp.wordLength (g₁ * g₂) ≤ gp.wordLength g₁ + gp.wordLength g₂ := by
  obtain ⟨L₁, hlen₁, heval₁⟩ := gp.exists_word_of_wordLength g₁
  obtain ⟨L₂, hlen₂, heval₂⟩ := gp.exists_word_of_wordLength g₂
  calc gp.wordLength (g₁ * g₂)
      ≤ (L₁ ++ L₂).length := by
        apply gp.wordLength_le_of_evalWord
        rw [gp.evalWord_append, heval₁, heval₂]
    _ = gp.wordLength g₁ + gp.wordLength g₂ := by simp [hlen₁, hlen₂]

lemma wordLength_gen_le_one (gp : GroupPresentation R G) (s : S) :
    gp.wordLength (gp.gen s) ≤ 1 := by
  have h : gp.evalWord [(s, true)] = gp.gen s := by simp
  exact gp.wordLength_le_of_evalWord h

lemma wordLength_map {H : Type*} [Group H] (gp : GroupPresentation R G) (e : G ≃* H) (g : G) :
    (gp.map e).wordLength (e g) = gp.wordLength g := by
  unfold wordLength
  congr 1
  ext n
  constructor
  · rintro ⟨L, hlen, heval⟩
    exact ⟨L, hlen, e.injective (by simpa [evalWord_map] using heval)⟩
  · rintro ⟨L, hlen, heval⟩
    exact ⟨L, hlen, by simpa [evalWord_map] using congrArg e heval⟩

/-- Word-length parity homomorphism `FreeGroup S →* Multiplicative (ZMod 2)` sending every
generator to `1 ∈ ZMod 2`. -/
def freeWordParity (S : Type*) : FreeGroup S →* Multiplicative (ZMod 2) :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ZMod 2))

lemma freeWordParity_def (S : Type*) :
    freeWordParity S = FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ZMod 2)) := by
  rfl

@[simp]
lemma freeWordParity_of (s : S) :
    freeWordParity S (FreeGroup.of s) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [freeWordParity_def]

lemma freeWordParity_mk (L : List (S × Bool)) :
    freeWordParity S (FreeGroup.mk L) = Multiplicative.ofAdd (L.length : ZMod 2) := by
  induction L with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one]
    rfl
  | cons a L ih =>
    have hcons : FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    rw [hcons, map_mul, ih]
    have ha : freeWordParity S (FreeGroup.mk [a]) = Multiplicative.ofAdd (1 : ZMod 2) := by
      rcases a with ⟨s, b⟩
      cases b with
      | true => exact freeWordParity_of s
      | false =>
        change freeWordParity S (FreeGroup.of s)⁻¹ = Multiplicative.ofAdd (1 : ZMod 2)
        rw [map_inv, freeWordParity_of]
        decide
    rw [ha, ← ofAdd_add]
    congr 1
    simp [add_comm]

/-- A relator set `R` has an odd-length relator if some `r ∈ R` has nontrivial parity. -/
def HasOddRelator (R : Set (FreeGroup S)) : Prop :=
  ∃ r ∈ R, freeWordParity S r ≠ 1

/-- Every relator in `R` has even word length. -/
def AllEvenRelators (R : Set (FreeGroup S)) : Prop :=
  ∀ r ∈ R, freeWordParity S r = 1

lemma hasOddRelator_iff (R : Set (FreeGroup S)) :
    HasOddRelator R ↔ ∃ r ∈ R, freeWordParity S r ≠ 1 := Iff.rfl

lemma allEvenRelators_iff (R : Set (FreeGroup S)) :
    AllEvenRelators R ↔ ∀ r ∈ R, freeWordParity S r = 1 := Iff.rfl

lemma not_hasOddRelator_iff (R : Set (FreeGroup S)) :
    ¬ HasOddRelator R ↔ AllEvenRelators R := by
  simp [HasOddRelator, AllEvenRelators]

lemma allEvenRelators_or_hasOddRelator (R : Set (FreeGroup S)) :
    AllEvenRelators R ∨ HasOddRelator R := by
  rw [← not_hasOddRelator_iff]
  exact em' (HasOddRelator R)

/-- When all relators in `R` have even length, word-length parity factors through `G`. -/
def lengthParity (gp : GroupPresentation R G) (hR : AllEvenRelators R) :
    G →* Multiplicative (ZMod 2) :=
  (PresentedGroup.toGroup (f := fun _ : S => Multiplicative.ofAdd (1 : ZMod 2))
    (fun r hr => hR r hr)).comp gp.mulEquiv.toMonoidHom

@[simp]
lemma lengthParity_gen (gp : GroupPresentation R G) (hR : AllEvenRelators R) (s : S) :
    gp.lengthParity hR (gp.gen s) = Multiplicative.ofAdd (1 : ZMod 2) := by
  unfold lengthParity gen freeHom
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply]
  exact PresentedGroup.toGroup.of (h := fun r hr => hR r hr)

lemma lengthParity_evalWord (gp : GroupPresentation R G) (hR : AllEvenRelators R)
    (L : List (S × Bool)) :
    gp.lengthParity hR (gp.evalWord L) = Multiplicative.ofAdd (L.length : ZMod 2) := by
  have hcomp :
      (gp.lengthParity hR).comp gp.freeHom = freeWordParity S := by
    apply FreeGroup.ext_hom
    intro s
    simp only [MonoidHom.comp_apply, freeWordParity_of]
    exact gp.lengthParity_gen hR s
  have h := DFunLike.congr_fun hcomp (FreeGroup.mk L)
  simpa [evalWord_def, freeWordParity_mk] using h

lemma lengthParity_eq_ofAdd_wordLength (gp : GroupPresentation R G) (hR : AllEvenRelators R)
    (g : G) :
    gp.lengthParity hR g = Multiplicative.ofAdd (gp.wordLength g : ZMod 2) := by
  obtain ⟨L, hlen, heval⟩ := gp.exists_word_of_wordLength g
  rw [← hlen, ← heval]
  exact gp.lengthParity_evalWord hR L

lemma even_wordLength_iff_lengthParity_eq_one (gp : GroupPresentation R G)
    (hR : AllEvenRelators R) (g : G) :
    Even (gp.wordLength g) ↔ gp.lengthParity hR g = 1 := by
  rw [gp.lengthParity_eq_ofAdd_wordLength hR g]
  change Even (gp.wordLength g) ↔
    Multiplicative.ofAdd (gp.wordLength g : ZMod 2) = Multiplicative.ofAdd (0 : ZMod 2)
  rw [Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff_even]

lemma odd_wordLength_iff_lengthParity_ne_one (gp : GroupPresentation R G)
    (hR : AllEvenRelators R) (g : G) :
    Odd (gp.wordLength g) ↔ gp.lengthParity hR g ≠ 1 := by
  rw [← Nat.not_even_iff_odd, gp.even_wordLength_iff_lengthParity_eq_one hR]

lemma gen_ne_one_of_allEvenRelators (gp : GroupPresentation R G) (hR : AllEvenRelators R)
    (s : S) : gp.gen s ≠ 1 := by
  intro h
  have h1 : gp.lengthParity hR (gp.gen s) = gp.lengthParity hR 1 := congrArg _ h
  rw [gp.lengthParity_gen hR s, MonoidHom.map_one] at h1
  have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by decide
  exact h01 h1

lemma nonempty_gen_of_nontrivial (gp : GroupPresentation R G) [Nontrivial G] : Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨L, rfl⟩ := gp.evalWord_surjective g
  cases L with
  | nil => exact hg gp.evalWord_nil
  | cons a _ => exact h.elim a.1

/-! ## Cayley adjacency, doubly stochastic random walks, and `TauCeti` Markov chains -/

/-- Undirected Cayley adjacency for a group presentation: `b = a * s` or `b = a * s⁻¹` for some
generator `s : S`, matching the word-length metric on `S ∪ S⁻¹`. -/
def cayleyAdj (gp : GroupPresentation R G) (a b : G) : Prop :=
  ∃ s : S, b = a * gp.gen s ∨ b = a * (gp.gen s)⁻¹

lemma cayleyAdj_iff (gp : GroupPresentation R G) (a b : G) :
    gp.cayleyAdj a b ↔ ∃ s : S, b = a * gp.gen s ∨ b = a * (gp.gen s)⁻¹ := Iff.rfl

lemma cayleyAdj_symm (gp : GroupPresentation R G) {a b : G} (h : gp.cayleyAdj a b) :
    gp.cayleyAdj b a := by
  rcases h with ⟨s, rfl | rfl⟩
  · exact ⟨s, Or.inr (by group)⟩
  · exact ⟨s, Or.inl (by group)⟩

lemma cayleyAdj_mul_left (gp : GroupPresentation R G) (c : G) {a b : G}
    (h : gp.cayleyAdj a b) : gp.cayleyAdj (c * a) (c * b) := by
  rcases h with ⟨s, rfl | rfl⟩
  · exact ⟨s, Or.inl (by group)⟩
  · exact ⟨s, Or.inr (by group)⟩

/-- A transition matrix `P` defines a doubly stochastic Cayley random walk `RW(G, P)` when `P`
is doubly stochastic and strictly positive precisely along Cayley edges of the presentation. -/
def IsCayleyWalkMatrix [Fintype G] [DecidableEq G]
    (gp : GroupPresentation R G) (P : Matrix G G ℝ) : Prop :=
  P ∈ doublyStochastic ℝ G ∧ ∀ a b : G, 0 < P a b ↔ gp.cayleyAdj a b

lemma isCayleyWalkMatrix_iff [Fintype G] [DecidableEq G]
    (gp : GroupPresentation R G) (P : Matrix G G ℝ) :
    gp.IsCayleyWalkMatrix P ↔
      P ∈ doublyStochastic ℝ G ∧ ∀ a b : G, 0 < P a b ↔ gp.cayleyAdj a b := Iff.rfl

section MarkovChain

variable [Fintype G] [DecidableEq G]

/-- View a doubly stochastic real matrix as a `rowStochastic ℝ≥0 G` matrix for `TauCeti`. -/
noncomputable def toRowStochasticNNReal {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) :
    Matrix.rowStochastic ℝ≥0 G :=
  ⟨Matrix.of fun a b => Real.toNNReal (P a b), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ => zero_le, fun a => ?_⟩
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Matrix.of_apply]
    have hnonneg : ∀ b, 0 ≤ P a b := fun b => nonneg_of_mem_doublyStochastic hP
    simp_rw [Real.coe_toNNReal _ (hnonneg _)]
    exact sum_row_of_mem_doublyStochastic hP a⟩

omit [Group G] in
lemma coe_toRowStochasticNNReal_val {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G)
    (a b : G) : ((toRowStochasticNNReal hP).val a b : ℝ) = P a b := by
  change (Real.toNNReal (P a b) : ℝ) = P a b
  exact Real.coe_toNNReal _ (nonneg_of_mem_doublyStochastic hP)

omit [Group G] in
lemma coe_toRowStochasticNNReal_pow_val {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G)
    (n : ℕ) (a b : G) :
    (((toRowStochasticNNReal hP ^ n).val a b : ℝ≥0) : ℝ) = (P ^ n) a b := by
  induction n generalizing a b with
  | zero =>
    change (((1 : Matrix G G ℝ≥0) a b : ℝ≥0) : ℝ) = (1 : Matrix G G ℝ) a b
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change ((((toRowStochasticNNReal hP ^ n).val *
      (toRowStochasticNNReal hP).val) a b : ℝ≥0) : ℝ) = (P ^ n * P) a b
    simp only [Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih a c, coe_toRowStochasticNNReal_val hP c b]

/-- The canonical `TauCeti` Markov transition kernel associated to a doubly stochastic matrix. -/
noncomputable def rwKernel [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) : Kernel G G :=
  Matrix.rowStochastic.toKernel (toRowStochasticNNReal hP)

omit [Group G] in
instance instIsMarkovKernelRwKernel [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) :
    IsMarkovKernel (rwKernel hP) := by
  unfold rwKernel
  infer_instance

/-- The canonical `TauCeti` Markov chain law of `RW(G, P)` started at the identity `1 ∈ G`. -/
noncomputable def rwMeasure [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) : Measure (ℕ → G) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (1 : G)) (rwKernel hP)

instance instIsProbabilityMeasureRwMeasure [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) :
    IsProbabilityMeasure (rwMeasure hP) := by
  unfold rwMeasure
  infer_instance

lemma rwMeasure_eval_singleton [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) (n : ℕ) (g : G) :
    (rwMeasure hP {ω : ℕ → G | ω n = g}).toReal = (P ^ n) 1 g := by
  unfold rwMeasure
  rw [Measure.markovChainLaw_setOf_apply_eq_comp]
  unfold rwKernel
  rw [← Matrix.rowStochastic.toKernel_pow]
  rw [Measure.bind_apply (.singleton g) (Kernel.aemeasurable _)]
  rw [lintegral_dirac' _ (Kernel.measurable_coe _ (.singleton g))]
  rw [Matrix.rowStochastic.toKernel_apply_singleton]
  rw [ENNReal.coe_toReal]
  exact coe_toRowStochasticNNReal_pow_val hP n 1 g

lemma rwExpectation_eq_sum [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {P : Matrix G G ℝ} (hP : P ∈ doublyStochastic ℝ G) (n : ℕ) (f : G → ℝ) :
    ∫ ω, f (ω n) ∂(rwMeasure hP) = ∑ g : G, (P ^ n) 1 g * f g := by
  have hmeas_eval : Measurable (fun ω : ℕ → G => ω n) := measurable_pi_apply n
  have hmeas_f : Measurable f := measurable_of_finite f
  rw [← integral_map hmeas_eval.aemeasurable hmeas_f.aestronglyMeasurable]
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [Measure.real_def, Measure.map_apply hmeas_eval (.singleton g)]
    have hpre : (fun ω : ℕ → G => ω n) ⁻¹' {g} = {ω : ℕ → G | ω n = g} := rfl
    rw [hpre, rwMeasure_eval_singleton hP n g, smul_eq_mul]
  · exact Integrable.of_finite

/-- The simple random walk transition matrix on `Cay(G, S ∪ S⁻¹)`: uniform over Cayley neighbors.
Serves as a canonical non-vacuity witness that `IsCayleyWalkMatrix` is inhabited on every
finite presented group with a nonempty generator set. -/
noncomputable def simpleRandomWalkMatrix (gp : GroupPresentation R G) : Matrix G G ℝ :=
  Matrix.of fun a b =>
    let _ : DecidablePred (fun x : G => gp.cayleyAdj 1 x) := Classical.decPred _
    let _ : Decidable (gp.cayleyAdj a b) := Classical.propDecidable _
    let deg := (Finset.univ.filter fun x : G => gp.cayleyAdj 1 x).card
    if gp.cayleyAdj a b then (deg : ℝ)⁻¹ else 0

lemma simpleRandomWalkMatrix_isCayleyWalkMatrix (gp : GroupPresentation R G) [Nonempty S] :
    gp.IsCayleyWalkMatrix gp.simpleRandomWalkMatrix := by
  classical
  set N1 : Finset G := Finset.univ.filter fun x : G => gp.cayleyAdj 1 x
  have hN1_pos : 0 < N1.card := by
    obtain ⟨s⟩ := ‹Nonempty S›
    refine Finset.card_pos.mpr ⟨gp.gen s, ?_⟩
    simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and, cayleyAdj_iff, one_mul]
    exact ⟨s, Or.inl rfl⟩
  have hN1_posR : (0 : ℝ) < N1.card := Nat.cast_pos.mpr hN1_pos
  have hcard_row : ∀ a : G, (Finset.univ.filter fun b : G => gp.cayleyAdj a b).card = N1.card := by
    intro a
    refine Finset.card_bij (fun b _ => a⁻¹ * b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, N1] at hb ⊢
      simpa using gp.cayleyAdj_mul_left a⁻¹ hb
    · intro b₁ _ b₂ _ h
      exact mul_left_cancel h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, N1] at hx
      refine ⟨a * x, ?_, by group⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using gp.cayleyAdj_mul_left a hx
  have hcard_col : ∀ b : G, (Finset.univ.filter fun a : G => gp.cayleyAdj a b).card = N1.card := by
    intro b
    have hEq : (Finset.univ.filter fun a : G => gp.cayleyAdj a b) =
        (Finset.univ.filter fun a : G => gp.cayleyAdj b a) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨gp.cayleyAdj_symm, gp.cayleyAdj_symm⟩
    rw [hEq, hcard_row b]
  have hdef : ∀ a b : G, gp.simpleRandomWalkMatrix a b =
      if gp.cayleyAdj a b then (N1.card : ℝ)⁻¹ else 0 := by
    intro a b
    simp only [simpleRandomWalkMatrix, Matrix.of_apply, N1]
  refine ⟨?_, ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · rw [hdef]
      split_ifs
      · exact inv_nonneg.mpr (le_of_lt hN1_posR)
      · exact le_rfl
    · simp_rw [hdef]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_row a]
      exact mul_inv_cancel₀ (ne_of_gt hN1_posR)
    · simp_rw [hdef]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_col b]
      exact mul_inv_cancel₀ (ne_of_gt hN1_posR)
  · intro a b
    rw [hdef]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => inv_pos.mpr hN1_posR⟩
    · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h' => absurd h' h⟩

end MarkovChain

end GroupPresentation

/-! ## Coxeter group presentations and Matsumoto braid lifts -/

section CoxeterArtin

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The canonical group presentation of a Coxeter system `cs : CoxeterSystem M W`. -/
def coxeterPresentation (cs : CoxeterSystem M W) :
    GroupPresentation M.relationsSet W :=
  ⟨cs.mulEquiv⟩

lemma coxeterPresentation_gen (cs : CoxeterSystem M W) (i : B) :
    (coxeterPresentation cs).gen i = cs.simple i := by
  rfl

/-- Every relator `(s_i s_j)^{M i j}` in a Coxeter matrix presentation has even length. -/
lemma allEvenRelators_coxeterMatrix (M : CoxeterMatrix B) :
    GroupPresentation.AllEvenRelators M.relationsSet := by
  intro r hr
  rcases hr with ⟨⟨i, j⟩, rfl⟩
  change GroupPresentation.freeWordParity B ((FreeGroup.of i * FreeGroup.of j) ^ M i j) = 1
  rw [map_pow, map_mul, GroupPresentation.freeWordParity_of, GroupPresentation.freeWordParity_of,
    ← ofAdd_add]
  have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [h2]
  change (1 : Multiplicative (ZMod 2)) ^ M i j = 1
  exact one_pow _

/-- The word length in `coxeterPresentation cs` coincides with `CoxeterSystem.length`. -/
lemma wordLength_coxeterPresentation (cs : CoxeterSystem M W) (w : W) :
    (coxeterPresentation cs).wordLength w = cs.length w := by
  apply le_antisymm
  · obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced w
    have heval : (coxeterPresentation cs).evalWord (ω.map (·, true)) = cs.wordProd ω := by
      clear hred
      induction ω with
      | nil => simp
      | cons i ω ih =>
        simp only [List.map_cons, GroupPresentation.evalWord_cons_true,
          coxeterPresentation_gen, CoxeterSystem.wordProd_cons, ih]
    calc (coxeterPresentation cs).wordLength (cs.wordProd ω)
        ≤ (ω.map (·, true)).length :=
          (coxeterPresentation cs).wordLength_le_of_evalWord heval
      _ = ω.length := List.length_map _
      _ = cs.length (cs.wordProd ω) := hred.eq.symm
  · obtain ⟨L, hlen, heval⟩ := (coxeterPresentation cs).exists_word_of_wordLength w
    have hprod : cs.wordProd (L.map Prod.fst) = (coxeterPresentation cs).evalWord L := by
      clear hlen heval
      induction L with
      | nil => simp
      | cons a L ih =>
        rcases a with ⟨i, b⟩
        cases b with
        | true =>
          simp only [List.map_cons, CoxeterSystem.wordProd_cons,
            GroupPresentation.evalWord_cons_true, coxeterPresentation_gen, ih]
        | false =>
          simp only [List.map_cons, CoxeterSystem.wordProd_cons,
            GroupPresentation.evalWord_cons_false, coxeterPresentation_gen,
            CoxeterSystem.inv_simple, ih]
    calc cs.length w
        = cs.length (cs.wordProd (L.map Prod.fst)) := by rw [hprod, heval]
      _ ≤ (L.map Prod.fst).length := cs.length_wordProd_le _
      _ = L.length := List.length_map _
      _ = (coxeterPresentation cs).wordLength w := hlen

/-- The canonical presentation of the Artin–Tits group `TauCeti.ArtinGroup M`. -/
def artinPresentation (M : CoxeterMatrix B) :
    GroupPresentation (TauCeti.artinRelationsSet M) (TauCeti.ArtinGroup M) :=
  presentedGroupPresentation (TauCeti.artinRelationsSet M)

lemma artinPresentation_gen (M : CoxeterMatrix B) (i : B) :
    (artinPresentation M).gen i = TauCeti.ArtinGroup.gen M i := by
  rw [artinPresentation, presentedGroupPresentation, GroupPresentation.gen_def,
    GroupPresentation.freeHom_apply]
  change (PresentedGroup.of i : TauCeti.ArtinGroup M) = TauCeti.ArtinGroup.gen M i
  exact TauCeti.ArtinGroup.of_eq_gen M i

/-- The word length `ℓ_{W̃}` on the Artin–Tits group `TauCeti.ArtinGroup M` in its standard
Artin generators `σ_i`. -/
noncomputable def artinWordLength (M : CoxeterMatrix B) (β : TauCeti.ArtinGroup M) : ℕ :=
  (artinPresentation M).wordLength β

lemma artinWordLength_def (M : CoxeterMatrix B) (β : TauCeti.ArtinGroup M) :
    artinWordLength M β = (artinPresentation M).wordLength β := by
  rfl

/-- The Matsumoto lift `w ↦ w̃` from a Coxeter group `W` to its Artin–Tits group
`TauCeti.ArtinGroup M`: for any reduced word `ω` of `w`, `braidLift cs w = (ω.map gen).prod`. -/
noncomputable def braidLift (cs : CoxeterSystem M W) : W → TauCeti.ArtinGroup M :=
  (TauCeti.existsUnique_reducedWordLift cs (TauCeti.ArtinGroup.gen M)
    (TauCeti.ArtinGroup.prod_map_gen_braidWord M)).choose

lemma braidLift_wordProd_of_isReduced (cs : CoxeterSystem M W) {ω : List B}
    (hω : cs.IsReduced ω) :
    braidLift cs (cs.wordProd ω) = (ω.map (TauCeti.ArtinGroup.gen M)).prod :=
  (TauCeti.existsUnique_reducedWordLift cs (TauCeti.ArtinGroup.gen M)
    (TauCeti.ArtinGroup.prod_map_gen_braidWord M)).choose_spec.1 ω hω

lemma toCoxeterGroup_braidLift (cs : CoxeterSystem M W) (w : W) :
    TauCeti.ArtinGroup.toCoxeterGroup cs (braidLift cs w) = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [braidLift_wordProd_of_isReduced cs hω]
  clear hω
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp [TauCeti.ArtinGroup.toCoxeterGroup_gen, CoxeterSystem.wordProd_cons, ih]

/-- The Matsumoto lift `w ↦ w̃` preserves word length: `ℓ_{W̃}(w̃) = ℓ_W(w)` (Section 4, L382). -/
theorem artinWordLength_braidLift (cs : CoxeterSystem M W) (w : W) :
    artinWordLength M (braidLift cs w) = cs.length w := by
  apply le_antisymm
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have heval : (artinPresentation M).evalWord (ω.map (·, true)) =
        braidLift cs (cs.wordProd ω) := by
      rw [braidLift_wordProd_of_isReduced cs hω]
      clear hω
      induction ω with
      | nil => simp
      | cons i ω ih =>
        simp only [List.map_cons, GroupPresentation.evalWord_cons_true,
          artinPresentation_gen, List.prod_cons, ih]
    calc artinWordLength M (braidLift cs (cs.wordProd ω))
        ≤ (ω.map (·, true)).length := (artinPresentation M).wordLength_le_of_evalWord heval
      _ = ω.length := List.length_map _
      _ = cs.length (cs.wordProd ω) := hω.eq.symm
  · obtain ⟨L, hlen, heval⟩ := (artinPresentation M).exists_word_of_wordLength (braidLift cs w)
    have hmap : cs.wordProd (L.map Prod.fst) =
        TauCeti.ArtinGroup.toCoxeterGroup cs ((artinPresentation M).evalWord L) := by
      clear hlen heval
      induction L with
      | nil => simp
      | cons a L ih =>
        rcases a with ⟨i, b⟩
        cases b with
        | true =>
          simp only [List.map_cons, CoxeterSystem.wordProd_cons,
            GroupPresentation.evalWord_cons_true, artinPresentation_gen, map_mul,
            TauCeti.ArtinGroup.toCoxeterGroup_gen, ih]
        | false =>
          simp only [List.map_cons, CoxeterSystem.wordProd_cons,
            GroupPresentation.evalWord_cons_false, artinPresentation_gen, map_mul, map_inv,
            TauCeti.ArtinGroup.toCoxeterGroup_gen, cs.inv_simple, ih]
    calc cs.length w
        = cs.length (TauCeti.ArtinGroup.toCoxeterGroup cs (braidLift cs w)) := by
          rw [toCoxeterGroup_braidLift]
      _ = cs.length (cs.wordProd (L.map Prod.fst)) := by rw [← heval, hmap]
      _ ≤ (L.map Prod.fst).length := cs.length_wordProd_le _
      _ = L.length := List.length_map _
      _ = artinWordLength M (braidLift cs w) := hlen

end CoxeterArtin

end

end Papers.arxiv_2507_21999

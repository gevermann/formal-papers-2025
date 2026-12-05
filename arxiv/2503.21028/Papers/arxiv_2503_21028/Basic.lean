module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Bertin, T. Zaïmi, "A
   characterization of the distances between Pisot numbers generating the same number field",
   arXiv:2503.21028, https://arxiv.org/abs/2503.21028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.Pisot.Basic

import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# Pisot Generators and Candidate Differences in a Real Number Field

Foundational definitions and elementary properties for the formalization of
Bertin and Zaïmi, *A characterization of the distances between Pisot numbers generating the same
number field* (`arXiv:2503.21028v1`, Section 1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_21028.realPlace`: the distinguished real infinite place of a number field
  `K` induced by a real embedding `σ₁ : K →+* ℝ`.
* `Papers.arxiv_2503_21028.IsRhoDiscrete`, `Papers.arxiv_2503_21028.IsUniformlyDiscreteSet`,
  `Papers.arxiv_2503_21028.IsRhoDenseIn`, `Papers.arxiv_2503_21028.IsRelativelyDenseIn`:
  interval formulations of uniform discreteness and relative density on `ℝ`.
* `Papers.arxiv_2503_21028.pisotSet`: the set `\wp_K` of Pisot numbers in `K` (embedded via
  `σ₁`) that generate `K` over `ℚ`.
* `Papers.arxiv_2503_21028.epsPisotSet`: the set of `\epsilon`-Pisot numbers generating `K`.
* `Papers.arxiv_2503_21028.pisotDiffCandidates`: the candidate difference set `E_K` of positive
  algebraic integers in `K` whose remaining Galois conjugates have modulus `< 2`.
* `Papers.arxiv_2503_21028.NonIdMixedSpace`, `Papers.arxiv_2503_21028.nonIdMixedEmbedding`,
  `Papers.arxiv_2503_21028.nonIdUnitPolydisc`: the non-identity mixed conjugate space
  `ℝ^{s-1} × ℂ^t`, evaluation map, and closed unit polydisc.
* `Papers.arxiv_2503_21028.pisotSet_gap_ge`,
  `Papers.arxiv_2503_21028.pisotSet_isRhoDiscrete`,
  `Papers.arxiv_2503_21028.pisotSet_inter_Icc_finite`,
  `Papers.arxiv_2503_21028.pisotDiffCandidates_inter_Icc_finite`: uniform discreteness of
  `\wp_K` with minimum gap `2 ^ (1 - d)` and local finiteness in bounded intervals.
* `Papers.arxiv_2503_21028.pisotSet_rat`, `Papers.arxiv_2503_21028.pisotDiffCandidates_rat`,
  `Papers.arxiv_2503_21028.pisotSet_eq_rat_of_finrank_eq_one`: explicit identification of the
  rational / degree-`1` case.

## Source correspondence

* `main.tex` (`arXiv:2503.21028v1`), Section 1 (`\wp_K`, `E_K`,
  uniform discreteness, relative density definitions, and the rational case `K = ℚ`).

## Formalization Notes

None in this module.
-/

public section

open NumberField NumberField.InfinitePlace Polynomial
open scoped IntermediateField NumberField

namespace Papers.arxiv_2503_21028

section RealIntervals

/-- A real subset `A` is `ρ`-discrete if `ρ > 0` and every half-open interval `(r, r + ρ]`
contains at most one element of `A`. -/
def IsRhoDiscrete (ρ : ℝ) (A : Set ℝ) : Prop :=
  0 < ρ ∧ ∀ r : ℝ, (A ∩ Set.Ioc r (r + ρ)).Subsingleton

@[simp, grind =]
theorem isRhoDiscrete_iff {ρ : ℝ} {A : Set ℝ} :
    IsRhoDiscrete ρ A ↔ 0 < ρ ∧ ∀ r : ℝ, (A ∩ Set.Ioc r (r + ρ)).Subsingleton :=
  Iff.rfl

/-- A real subset `A` is uniformly discrete if it is `ρ`-discrete for some `ρ > 0`. -/
def IsUniformlyDiscreteSet (A : Set ℝ) : Prop :=
  ∃ ρ : ℝ, IsRhoDiscrete ρ A

@[simp, grind =]
theorem isUniformlyDiscreteSet_iff {A : Set ℝ} :
    IsUniformlyDiscreteSet A ↔ ∃ ρ : ℝ, IsRhoDiscrete ρ A :=
  Iff.rfl

/-- A real subset `A` is `ρ`-dense in `I` if `ρ > 0` and every subinterval `(r, r + ρ] ⊆ I`
contains at least one element of `A`. -/
def IsRhoDenseIn (ρ : ℝ) (A I : Set ℝ) : Prop :=
  0 < ρ ∧ ∀ r : ℝ, Set.Ioc r (r + ρ) ⊆ I → (A ∩ Set.Ioc r (r + ρ)).Nonempty

@[simp, grind =]
theorem isRhoDenseIn_iff {ρ : ℝ} {A I : Set ℝ} :
    IsRhoDenseIn ρ A I ↔
      0 < ρ ∧ ∀ r : ℝ, Set.Ioc r (r + ρ) ⊆ I → (A ∩ Set.Ioc r (r + ρ)).Nonempty :=
  Iff.rfl

/-- A real subset `A` is relatively dense in `I` if it is `ρ`-dense in `I` for some `ρ > 0`. -/
def IsRelativelyDenseIn (A I : Set ℝ) : Prop :=
  ∃ ρ : ℝ, IsRhoDenseIn ρ A I

@[simp, grind =]
theorem isRelativelyDenseIn_iff {A I : Set ℝ} :
    IsRelativelyDenseIn A I ↔ ∃ ρ : ℝ, IsRhoDenseIn ρ A I :=
  Iff.rfl

end RealIntervals

section RealPlace

variable {K : Type*} [Field K]

/-- The real infinite place of `K` associated to a real embedding `σ₁ : K →+* ℝ`. -/
noncomputable def realPlace (σ₁ : K →+* ℝ) : InfinitePlace K :=
  InfinitePlace.mk (Complex.ofRealHom.comp σ₁)

theorem realPlace_def (σ₁ : K →+* ℝ) :
    realPlace σ₁ = InfinitePlace.mk (Complex.ofRealHom.comp σ₁) := by
  rfl

private lemma complexEmbedding_isReal_ofReal_comp (σ₁ : K →+* ℝ) :
    ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ₁) :=
  RingHom.ext fun x ↦ by simp

/-- The infinite place `realPlace σ₁` is real. -/
theorem realPlace_isReal (σ₁ : K →+* ℝ) : IsReal (realPlace σ₁) :=
  ⟨Complex.ofRealHom.comp σ₁, complexEmbedding_isReal_ofReal_comp σ₁, rfl⟩

/-- Evaluation of `realPlace σ₁` at `x : K` equals `|σ₁ x|`. -/
@[simp]
theorem realPlace_apply (σ₁ : K →+* ℝ) (x : K) : realPlace σ₁ x = |σ₁ x| := by
  simp [realPlace, InfinitePlace.apply]

/-- The canonical complex embedding of `realPlace σ₁` coincides with `Complex.ofRealHom ∘ σ₁`. -/
@[simp]
theorem realPlace_embedding_apply (σ₁ : K →+* ℝ) (x : K) :
    (realPlace σ₁).embedding x = (σ₁ x : ℂ) := by
  rw [realPlace, InfinitePlace.embedding_mk_eq_of_isReal (complexEmbedding_isReal_ofReal_comp σ₁)]
  rfl

/-- The canonical real embedding associated to `realPlace σ₁` is `σ₁`. -/
@[simp]
theorem embedding_of_isReal_realPlace (σ₁ : K →+* ℝ) (x : K) :
    embedding_of_isReal (realPlace_isReal σ₁) x = σ₁ x := by
  have h1 : Complex.ofRealHom (embedding_of_isReal (realPlace_isReal σ₁) x) =
      (realPlace σ₁).embedding x := embedding_of_isReal_apply (realPlace_isReal σ₁) x
  exact Complex.ofReal_injective (h1.trans (realPlace_embedding_apply σ₁ x))

/-- A number field admitting a real embedding `σ₁ : K →+* ℝ` has at least one real place. -/
theorem one_le_nrRealPlaces [NumberField K] (σ₁ : K →+* ℝ) :
    1 ≤ nrRealPlaces K := by
  classical
  rw [nrRealPlaces]
  exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨⟨realPlace σ₁, realPlace_isReal σ₁⟩⟩)

/-- The total number of infinite places of `K` equals `s + t`. -/
theorem card_infinitePlace_eq [NumberField K] :
    Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K := by
  classical
  rw [nrRealPlaces, nrComplexPlaces, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun w ↦ if h : IsReal w then Sum.inl ⟨w, h⟩
        else Sum.inr ⟨w, not_isReal_iff_isComplex.mp h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun w ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨w, hw⟩ | ⟨w, hw⟩
        · simp [hw]
        · have hnr : ¬ IsReal w := not_isReal_iff_isComplex.mpr hw
          simp [hnr] }

/-- The number of non-identity infinite places `w ≠ realPlace σ₁` equals `s + t - 1`. -/
theorem natCard_ne_realPlace_eq [NumberField K] (σ₁ : K →+* ℝ) :
    Nat.card {w : InfinitePlace K // w ≠ realPlace σ₁} =
      nrRealPlaces K + nrComplexPlaces K - 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ realPlace σ₁} =
      Fintype.card (InfinitePlace K) - Fintype.card {w : InfinitePlace K // w = realPlace σ₁} :=
    Fintype.card_subtype_compl (fun w : InfinitePlace K ↦ w = realPlace σ₁)
  have hone : Fintype.card {w : InfinitePlace K // w = realPlace σ₁} = 1 := Fintype.card_unique
  rw [hcard, hone, card_infinitePlace_eq]

end RealPlace

section Definitions

variable (K : Type*) [Field K] [NumberField K] (σ₁ : K →+* ℝ)

/-- The non-identity mixed conjugate space `ℝ^{s-1} × ℂ^t` indexed by the real infinite places
`w ≠ realPlace σ₁` and the complex infinite places of `K`. -/
abbrev NonIdMixedSpace : Type _ :=
  ({w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁} → ℝ) ×
    ({w : InfinitePlace K // IsComplex w} → ℂ)

/-- The non-identity conjugate evaluation map `γ ↦ (σ₂(γ), …, σ_{s+t}(γ))` from `K` into
`NonIdMixedSpace K σ₁`. -/
noncomputable def nonIdMixedEmbedding (x : K) : NonIdMixedSpace K σ₁ :=
  (fun w ↦ embedding_of_isReal w.prop.1 x, fun w ↦ w.val.embedding x)

omit [NumberField K] in
theorem nonIdMixedEmbedding_def (x : K) :
    nonIdMixedEmbedding K σ₁ x =
      (fun w ↦ embedding_of_isReal w.prop.1 x, fun w ↦ w.val.embedding x) := by
  rfl

omit [NumberField K] in
@[simp]
theorem nonIdMixedEmbedding_fst_apply (x : K)
    (w : {w : InfinitePlace K // IsReal w ∧ w ≠ realPlace σ₁}) :
    (nonIdMixedEmbedding K σ₁ x).1 w = embedding_of_isReal w.prop.1 x := by
  rfl

omit [NumberField K] in
@[simp]
theorem nonIdMixedEmbedding_snd_apply (x : K) (w : {w : InfinitePlace K // IsComplex w}) :
    (nonIdMixedEmbedding K σ₁ x).2 w = w.val.embedding x := by
  rfl

/-- The closed unit polydisc `[-1, 1]^{s-1} × {z ∈ ℂ | ‖z‖ ≤ 1}^t` inside
`NonIdMixedSpace K σ₁`. -/
noncomputable def nonIdUnitPolydisc : Set (NonIdMixedSpace K σ₁) :=
  (Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1)

omit [NumberField K] in
@[simp, grind =]
theorem mem_nonIdUnitPolydisc_iff {p : NonIdMixedSpace K σ₁} :
    p ∈ nonIdUnitPolydisc K σ₁ ↔
      (∀ w, p.1 w ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ w, p.2 w ∈ Metric.closedBall (0 : ℂ) 1 := by
  simp only [nonIdUnitPolydisc, Set.mem_prod, Set.mem_univ_pi]

/-- The set `\wp_K` of Pisot numbers in `K` (embedded into `ℝ` via `σ₁`) that generate `K` over
`ℚ`. -/
def pisotSet : Set ℝ :=
  {x : ℝ | ∃ θ : K, σ₁ θ = x ∧ TauCeti.IsPisot x ∧ ℚ⟮θ⟯ = ⊤}

@[simp, grind =]
theorem mem_pisotSet_iff {x : ℝ} :
    x ∈ pisotSet K σ₁ ↔ ∃ θ : K, σ₁ θ = x ∧ TauCeti.IsPisot x ∧ ℚ⟮θ⟯ = ⊤ :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Membership of an embedded field element `σ₁ θ` in `pisotSet K σ₁`. -/
theorem apply_mem_pisotSet_iff {θ : K} :
    σ₁ θ ∈ pisotSet K σ₁ ↔ TauCeti.IsPisot (σ₁ θ) ∧ ℚ⟮θ⟯ = ⊤ := by
  rw [mem_pisotSet_iff]
  refine ⟨fun ⟨θ', hθ', hpis, hgen⟩ ↦ ?_, fun ⟨hpis, hgen⟩ ↦ ⟨θ, rfl, hpis, hgen⟩⟩
  obtain rfl := σ₁.injective hθ'
  exact ⟨hpis, hgen⟩

/-- The set `\wp_K^{(\epsilon)}` of `\epsilon`-Pisot numbers in `K` (embedded into `ℝ` via `σ₁`)
that generate `K` over `ℚ`: real algebraic integers `θ > 1` with `K = ℚ(θ)` whose other conjugates
have modulus `< ε`. -/
def epsPisotSet (ε : ℝ) : Set ℝ :=
  {x : ℝ | ∃ θ : 𝓞 K, σ₁ (θ : K) = x ∧ 1 < x ∧
    (∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) < ε) ∧ ℚ⟮(θ : K)⟯ = ⊤}

@[simp, grind =]
theorem mem_epsPisotSet_iff {ε x : ℝ} :
    x ∈ epsPisotSet K σ₁ ε ↔
      ∃ θ : 𝓞 K, σ₁ (θ : K) = x ∧ 1 < x ∧
        (∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) < ε) ∧ ℚ⟮(θ : K)⟯ = ⊤ :=
  Iff.of_eq Set.mem_ofPred_eq

/-- The set `E_K` of positive algebraic integers `β` in `K` (embedded via `σ₁`) whose images
under all non-identity embeddings of `K` into `ℂ` have modulus `< 2`. -/
def pisotDiffCandidates : Set ℝ :=
  {x : ℝ | ∃ β : 𝓞 K, σ₁ (β : K) = x ∧ 0 < x ∧
    ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (β : K) < 2}

omit [NumberField K] in
@[simp, grind =]
theorem mem_pisotDiffCandidates_iff {x : ℝ} :
    x ∈ pisotDiffCandidates K σ₁ ↔
      ∃ β : 𝓞 K, σ₁ (β : K) = x ∧ 0 < x ∧
        ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (β : K) < 2 :=
  Iff.of_eq Set.mem_ofPred_eq

end Definitions

section ConjugateCharacterizations

variable {K : Type*} [Field K] [NumberField K] {σ₁ : K →+* ℝ}

private lemma minpoly_rat_apply_realHom (θ : K) :
    minpoly ℚ (σ₁ θ) = minpoly ℚ θ :=
  minpoly.algHom_eq σ₁.toRatAlgHom σ₁.injective θ

private lemma rootSet_minpoly_apply_realHom (θ : K) :
    (minpoly ℚ (σ₁ θ)).rootSet ℂ = Set.range (fun φ : K →+* ℂ ↦ φ θ) := by
  rw [minpoly_rat_apply_realHom, NumberField.Embeddings.range_eval_eq_rootSet_minpoly]

/-- Every element of `pisotSet K σ₁` comes from an algebraic integer `θ : 𝓞 K` with `1 < σ₁ θ`,
`w θ < 1` at all infinite places `w ≠ realPlace σ₁`, and `ℚ⟮(θ : K)⟯ = ⊤`. -/
theorem exists_ringOfIntegers_of_mem_pisotSet {x : ℝ} (hx : x ∈ pisotSet K σ₁) :
    ∃ θ : 𝓞 K, σ₁ (θ : K) = x ∧ 1 < x ∧
      (∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) < 1) ∧ ℚ⟮(θ : K)⟯ = ⊤ := by
  rw [mem_pisotSet_iff] at hx
  obtain ⟨θ₀, rfl, hpis, hgen⟩ := hx
  have hint_K : IsIntegral ℤ θ₀ := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hpis.isIntegral
    refine ⟨p, hp_monic, ?_⟩
    apply σ₁.injective
    rw [map_zero, ← hp_eval, Polynomial.hom_eval₂ p (algebraMap ℤ K) σ₁ θ₀,
      Subsingleton.elim (σ₁.comp (algebraMap ℤ K)) (algebraMap ℤ ℝ)]
  let θ : 𝓞 K := ⟨θ₀, hint_K⟩
  refine ⟨θ, rfl, hpis.one_lt, fun w hw ↦ ?_, hgen⟩
  have hmem : w.embedding (θ : K) ∈ (minpoly ℚ (σ₁ (θ : K))).rootSet ℂ := by
    rw [rootSet_minpoly_apply_realHom]
    exact ⟨w.embedding, rfl⟩
  have hne : w.embedding (θ : K) ≠ ((σ₁ (θ : K) : ℝ) : ℂ) := by
    intro heq
    let f : K →ₐ[ℚ] ℂ := w.embedding.toRatAlgHom
    let g : K →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp σ₁).toRatAlgHom
    have heq_hom : w.embedding = Complex.ofRealHom.comp σ₁ := by
      ext z
      have hz_mem : z ∈ ℚ⟮θ₀⟯ := by rw [hgen]; trivial
      rcases (IntermediateField.mem_adjoin_simple_iff ℚ z).mp hz_mem with ⟨p, s, hp⟩
      have hfz : f z = aeval (f (θ : K)) p / aeval (f (θ : K)) s := by
        change f z = aeval (f θ₀) p / aeval (f θ₀) s
        rw [hp, map_div₀, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
      have hgz : g z = aeval (g (θ : K)) p / aeval (g (θ : K)) s := by
        change g z = aeval (g θ₀) p / aeval (g θ₀) s
        rw [hp, map_div₀, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply]
      have hfgθ : f (θ : K) = g (θ : K) := heq
      change f z = g z
      rw [hfz, hgz, hfgθ]
    apply hw
    rw [← InfinitePlace.mk_embedding w, heq_hom, realPlace]
  rw [← InfinitePlace.norm_embedding_eq]
  exact hpis.hasConjugatesLtOne.norm_lt_one hmem hne

/-- For an algebraic integer `θ : 𝓞 K`, `σ₁ θ` belongs to `pisotSet K σ₁` if and only if
`1 < σ₁ θ` and `w θ < 1` at every infinite place `w ≠ realPlace σ₁`. -/
theorem mem_pisotSet_of_ringOfIntegers_iff (θ : 𝓞 K) :
    σ₁ (θ : K) ∈ pisotSet K σ₁ ↔
      1 < σ₁ (θ : K) ∧ ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) < 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, hw⟩ ↦ ?_⟩
  · obtain ⟨θ', hθ', h1, hw, _⟩ := exists_ringOfIntegers_of_mem_pisotSet h
    have heq : θ' = θ := Subtype.ext (σ₁.injective hθ')
    subst heq
    exact ⟨h1, hw⟩
  · have hθ_ne : θ ≠ 0 := by
      intro h0
      subst h0
      simp at h1
      linarith
    have hgen : ℚ⟮(θ : K)⟯ = ⊤ :=
      NumberField.is_primitive_element_of_infinitePlace_lt hθ_ne
        (fun w' hw' ↦ hw w' hw') (Or.inl (realPlace_isReal σ₁))
    have hpis : TauCeti.IsPisot (σ₁ (θ : K)) := by
      rw [TauCeti.isPisot_iff_rootSet_minpoly_rat]
      refine ⟨h1, IsIntegral.map σ₁.toIntAlgHom θ.2, fun γ hγ hne ↦ ?_⟩
      rw [rootSet_minpoly_apply_realHom] at hγ
      obtain ⟨φ, rfl⟩ := hγ
      have hmk_ne : InfinitePlace.mk φ ≠ realPlace σ₁ := by
        intro heq
        have hconj := InfinitePlace.mk_eq_iff.mp heq
        rcases hconj with hφ | hφ
        · apply hne
          exact DFunLike.congr_fun hφ (θ : K)
        · apply hne
          have h1' : starRingEnd ℂ (φ (θ : K)) = Complex.ofRealHom (σ₁ (θ : K)) :=
            DFunLike.congr_fun hφ (θ : K)
          have h2' := congrArg (starRingEnd ℂ) h1'
          simpa using h2'
      rw [← InfinitePlace.apply]
      exact hw (InfinitePlace.mk φ) hmk_ne
    rw [mem_pisotSet_iff]
    exact ⟨(θ : K), rfl, hpis, hgen⟩

/-- Every element of `pisotSet K σ₁` is strictly greater than `1`. -/
theorem one_lt_of_mem_pisotSet {x : ℝ} (hx : x ∈ pisotSet K σ₁) : 1 < x := by
  rw [mem_pisotSet_iff] at hx
  obtain ⟨_, _, hpis, _⟩ := hx
  exact hpis.one_lt

/-- Every element of `pisotSet K σ₁` is a Pisot number (`TauCeti.IsPisot`). -/
theorem isPisot_of_mem_pisotSet {x : ℝ} (hx : x ∈ pisotSet K σ₁) : TauCeti.IsPisot x := by
  rw [mem_pisotSet_iff] at hx
  obtain ⟨_, _, hpis, _⟩ := hx
  exact hpis

/-- When `ε ≤ 1`, an algebraic integer `θ : 𝓞 K` has `σ₁ θ ∈ epsPisotSet K σ₁ ε` iff `1 < σ₁ θ`
and `w θ < ε` at every infinite place `w ≠ realPlace σ₁`. -/
theorem mem_epsPisotSet_of_le_one_iff {ε : ℝ} (hε : ε ≤ 1) (θ : 𝓞 K) :
    σ₁ (θ : K) ∈ epsPisotSet K σ₁ ε ↔
      1 < σ₁ (θ : K) ∧ ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) < ε := by
  rw [mem_epsPisotSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ', hθ', h1, hw, _⟩
    have heq : θ' = θ := Subtype.ext (σ₁.injective hθ')
    subst heq
    exact ⟨h1, hw⟩
  · rintro ⟨h1, hw⟩
    have hθ_ne : θ ≠ 0 := by
      intro h0
      subst h0
      simp at h1
      linarith
    have hgen : ℚ⟮(θ : K)⟯ = ⊤ :=
      NumberField.is_primitive_element_of_infinitePlace_lt hθ_ne
        (fun w' hw' ↦ (hw w' hw').trans_le hε) (Or.inl (realPlace_isReal σ₁))
    exact ⟨θ, rfl, h1, hw, hgen⟩

/-- For `ε = 1`, `epsPisotSet K σ₁ 1` coincides with `pisotSet K σ₁`. -/
@[simp]
theorem epsPisotSet_one_eq_pisotSet (σ₁ : K →+* ℝ) :
    epsPisotSet K σ₁ 1 = pisotSet K σ₁ := by
  ext x
  rw [mem_epsPisotSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, rfl, h1, hw, _⟩
    exact (mem_pisotSet_of_ringOfIntegers_iff θ).mpr ⟨h1, hw⟩
  · intro hx
    obtain ⟨θ, rfl, h1, hw, hgen⟩ := exists_ringOfIntegers_of_mem_pisotSet hx
    exact ⟨θ, rfl, h1, hw, hgen⟩

/-- For any `ε ≤ 1`, `epsPisotSet K σ₁ ε` is contained in `pisotSet K σ₁`. -/
theorem epsPisotSet_subset_pisotSet {ε : ℝ} (hε : ε ≤ 1) :
    epsPisotSet K σ₁ ε ⊆ pisotSet K σ₁ := by
  intro x hx
  rw [mem_epsPisotSet_iff] at hx
  obtain ⟨θ, rfl, h1, hw, _⟩ := hx
  exact (mem_pisotSet_of_ringOfIntegers_iff θ).mpr
    ⟨h1, fun w hw' ↦ (hw w hw').trans_le hε⟩

/-- The positive difference `x - y` of any two elements `y < x` in `pisotSet K σ₁` belongs to
`pisotDiffCandidates K σ₁`. -/
theorem sub_mem_pisotDiffCandidates {x y : ℝ} (hx : x ∈ pisotSet K σ₁) (hy : y ∈ pisotSet K σ₁)
    (hyx : y < x) : x - y ∈ pisotDiffCandidates K σ₁ := by
  obtain ⟨θ, rfl, _, hwθ, _⟩ := exists_ringOfIntegers_of_mem_pisotSet hx
  obtain ⟨η, rfl, _, hwη, _⟩ := exists_ringOfIntegers_of_mem_pisotSet hy
  rw [mem_pisotDiffCandidates_iff]
  refine ⟨θ - η, by simp, sub_pos.mpr hyx, fun w hw ↦ ?_⟩
  simp only [map_sub]
  have htri : w ((θ : K) - (η : K)) ≤ w (θ : K) + w (η : K) := by
    have h := w.1.sub_le (θ : K) 0 (η : K)
    simpa [InfinitePlace.coe_apply] using h
  calc w ((θ : K) - (η : K)) ≤ w (θ : K) + w (η : K) := htri
    _ < 1 + 1 := add_lt_add (hwθ w hw) (hwη w hw)
    _ = 2 := by norm_num

end ConjugateCharacterizations

section Discreteness

variable {K : Type*} [Field K] [NumberField K] {σ₁ : K →+* ℝ}

/-- Any two distinct elements `y < x` of `pisotSet K σ₁` are separated by at least
`2 ^ (1 - d)`, where `d = Module.finrank ℚ K`. -/
theorem pisotSet_gap_ge {x y : ℝ} (hx : x ∈ pisotSet K σ₁) (hy : y ∈ pisotSet K σ₁)
    (hyx : y < x) :
    (2 : ℝ) ^ (1 - (Module.finrank ℚ K : ℤ)) ≤ x - y := by
  classical
  obtain ⟨θ, rfl, _, hwθ, _⟩ := exists_ringOfIntegers_of_mem_pisotSet hx
  obtain ⟨η, rfl, _, hwη, _⟩ := exists_ringOfIntegers_of_mem_pisotSet hy
  let δ : 𝓞 K := θ - η
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have heq : σ₁ (θ : K) = σ₁ (η : K) := by
      have : (δ : K) = 0 := congrArg Subtype.val h0
      simp only [δ, map_sub, sub_eq_zero] at this
      exact congrArg σ₁ this
    linarith
  have hnorm_ge : (1 : ℝ) ≤ ((|Algebra.norm ℚ (δ : K)| : ℚ) : ℝ) := by
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ δ| :=
      Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hδ_ne)
    have h2 : ((Algebra.norm ℤ δ : ℤ) : ℚ) = Algebra.norm ℚ (δ : K) :=
      Algebra.coe_norm_int δ
    have h3 : (1 : ℝ) ≤ ((|Algebra.norm ℤ δ| : ℤ) : ℝ) := by exact_mod_cast h1
    have h4 : (((|Algebra.norm ℤ δ| : ℤ) : ℚ) : ℝ) = ((|Algebra.norm ℚ (δ : K)| : ℚ) : ℝ) := by
      push_cast [h2]
      rfl
    rwa [← Rat.cast_intCast, h4] at h3
  have hprod_eq : (∏ w : InfinitePlace K, w (δ : K) ^ mult w) =
      ((|Algebra.norm ℚ (δ : K)| : ℚ) : ℝ) :=
    NumberField.InfinitePlace.prod_eq_abs_norm (δ : K)
  let w₁ : InfinitePlace K := realPlace σ₁
  have hw₁_apply : w₁ (δ : K) ^ mult w₁ = σ₁ (θ : K) - σ₁ (η : K) := by
    rw [(realPlace_isReal σ₁).mult_eq_one, pow_one, realPlace_apply]
    simp only [δ, map_sub, abs_of_pos (sub_pos.mpr hyx)]
  have hother_le :
      (∏ w ∈ Finset.univ.erase w₁, w (δ : K) ^ mult w) ≤
        (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by
    calc (∏ w ∈ Finset.univ.erase w₁, w (δ : K) ^ mult w)
        ≤ ∏ w ∈ Finset.univ.erase w₁, (2 : ℝ) ^ mult w := by
          gcongr with w hw
          have hne : w ≠ w₁ := (Finset.mem_erase.mp hw).1
          have hlt : w (δ : K) < 2 := by
            simp only [δ, map_sub]
            have htri : w ((θ : K) - (η : K)) ≤ w (θ : K) + w (η : K) := by
              have h := w.1.sub_le (θ : K) 0 (η : K)
              simpa [InfinitePlace.coe_apply] using h
            calc w ((θ : K) - (η : K)) ≤ w (θ : K) + w (η : K) := htri
              _ < 1 + 1 := add_lt_add (hwθ w hne) (hwη w hne)
              _ = 2 := by norm_num
          exact hlt.le
      _ = (2 : ℝ) ^ (∑ w ∈ Finset.univ.erase w₁, mult w) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by
          congr 1
          have hsum := NumberField.InfinitePlace.sum_mult_eq (K := K)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₁),
            (realPlace_isReal σ₁).mult_eq_one] at hsum
          omega
  have hmul : (1 : ℝ) ≤ (σ₁ (θ : K) - σ₁ (η : K)) * (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by
    calc (1 : ℝ) ≤ ((|Algebra.norm ℚ (δ : K)| : ℚ) : ℝ) := hnorm_ge
      _ = ∏ w : InfinitePlace K, w (δ : K) ^ mult w := hprod_eq.symm
      _ = w₁ (δ : K) ^ mult w₁ * ∏ w ∈ Finset.univ.erase w₁, w (δ : K) ^ mult w := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₁)]
      _ ≤ (σ₁ (θ : K) - σ₁ (η : K)) * (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by
          rw [hw₁_apply]
          exact mul_le_mul_of_nonneg_left hother_le (sub_nonneg.mpr hyx.le)
  have hd_pos : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt Module.finrank_pos
  have hexp : (1 : ℤ) - (Module.finrank ℚ K : ℤ) = -((Module.finrank ℚ K - 1 : ℕ) : ℤ) := by
    omega
  rw [hexp, zpow_neg, zpow_natCast]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Module.finrank ℚ K - 1) := by positivity
  rw [inv_le_comm₀ hpow_pos (sub_pos.mpr hyx)]
  have hdiv : 1 / (σ₁ (θ : K) - σ₁ (η : K)) ≤ (2 : ℝ) ^ (Module.finrank ℚ K - 1) :=
    (div_le_iff₀ (sub_pos.mpr hyx)).mpr (by linarith)
  simpa [one_div] using hdiv

/-- `pisotSet K σ₁` is uniformly discrete: every half-open interval `(r, r + 2 ^ (1 - d)]`
contains at most one element of `pisotSet K σ₁`. -/
theorem pisotSet_uniformDiscrete (r : ℝ) :
    ((pisotSet K σ₁) ∩
      Set.Ioc r (r + (2 : ℝ) ^ (1 - (Module.finrank ℚ K : ℤ)))).Subsingleton := by
  intro x hx y hy
  by_contra hne
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hgap := pisotSet_gap_ge hy.1 hx.1 hxy
    linarith [hx.2.1, hy.2.2]
  · exact hne rfl
  · have hgap := pisotSet_gap_ge hx.1 hy.1 hyx
    linarith [hy.2.1, hx.2.2]

/-- `pisotSet K σ₁` is `2 ^ (1 - d)`-discrete. -/
theorem pisotSet_isRhoDiscrete (σ₁ : K →+* ℝ) :
    IsRhoDiscrete ((2 : ℝ) ^ (1 - (Module.finrank ℚ K : ℤ))) (pisotSet K σ₁) :=
  ⟨by positivity, pisotSet_uniformDiscrete⟩

/-- `pisotSet K σ₁` is uniformly discrete. -/
theorem pisotSet_isUniformlyDiscreteSet (σ₁ : K →+* ℝ) :
    IsUniformlyDiscreteSet (pisotSet K σ₁) :=
  ⟨_, pisotSet_isRhoDiscrete σ₁⟩

private lemma bounded_conjugates_inter_Icc_finite (M : ℝ) (a b : ℝ) :
    ({x : ℝ | ∃ θ : 𝓞 K, σ₁ (θ : K) = x ∧
        ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) ≤ M} ∩ Set.Icc a b).Finite := by
  let B : ℝ := max (max |a| |b|) M
  let toCan : 𝓞 K → (K →+* ℂ) → ℂ := fun x ↦ NumberField.canonicalEmbedding K (x : K)
  let S_can : Set ((K →+* ℂ) → ℂ) :=
    (NumberField.canonicalEmbedding.integerLattice K : Set ((K →+* ℂ) → ℂ)) ∩
      Metric.closedBall 0 B
  have hfin_can : S_can.Finite :=
    NumberField.canonicalEmbedding.integerLattice.inter_ball_finite (K := K) B
  have hinj : Function.Injective toCan :=
    (NumberField.canonicalEmbedding_injective K).comp Subtype.val_injective
  have hfin_int : (toCan ⁻¹' S_can).Finite := hfin_can.preimage hinj.injOn
  have hsub :
      {x : ℝ | ∃ θ : 𝓞 K, σ₁ (θ : K) = x ∧
        ∀ w : InfinitePlace K, w ≠ realPlace σ₁ → w (θ : K) ≤ M} ∩ Set.Icc a b ⊆
        (fun x : 𝓞 K ↦ σ₁ (x : K)) '' (toCan ⁻¹' S_can) := by
    rintro x ⟨⟨θ, rfl, hwθ⟩, hab⟩
    refine ⟨θ, ⟨⟨(θ : K), ⟨θ, rfl⟩, rfl⟩, ?_⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, NumberField.canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    by_cases hw : InfinitePlace.mk φ = realPlace σ₁
    · rw [hw, realPlace_apply]
      have ha' : -B ≤ σ₁ (θ : K) := by
        have h1 : -|a| ≤ a := neg_abs_le a
        have h2 : |a| ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith [hab.1]
      have hb' : σ₁ (θ : K) ≤ B := by
        have h1 : b ≤ |b| := le_abs_self b
        have h2 : |b| ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith [hab.2]
      exact abs_le.mpr ⟨ha', hb'⟩
    · exact (hwθ (InfinitePlace.mk φ) hw).trans (le_max_right _ _)
  exact (hfin_int.image _).subset hsub

/-- Every closed bounded interval `[a, b]` contains only finitely many elements of
`pisotSet K σ₁`. -/
theorem pisotSet_inter_Icc_finite (a b : ℝ) :
    ((pisotSet K σ₁) ∩ Set.Icc a b).Finite := by
  refine (bounded_conjugates_inter_Icc_finite (σ₁ := σ₁) 1 a b).subset ?_
  rintro x ⟨hx, hab⟩
  obtain ⟨θ, rfl, _, hwθ, _⟩ := exists_ringOfIntegers_of_mem_pisotSet hx
  exact ⟨⟨θ, rfl, fun w hw ↦ (hwθ w hw).le⟩, hab⟩

/-- Every closed bounded interval `[a, b]` contains only finitely many elements of
`pisotDiffCandidates K σ₁`. -/
theorem pisotDiffCandidates_inter_Icc_finite (a b : ℝ) :
    ((pisotDiffCandidates K σ₁) ∩ Set.Icc a b).Finite := by
  refine (bounded_conjugates_inter_Icc_finite (σ₁ := σ₁) 2 a b).subset ?_
  rintro x ⟨hx, hab⟩
  obtain ⟨β, rfl, _, hwβ⟩ := hx
  exact ⟨⟨β, rfl, fun w hw ↦ (hwβ w hw).le⟩, hab⟩

/-- `pisotSet K σ₁` is bounded below (by `1`). -/
theorem pisotSet_bddBelow : BddBelow (pisotSet K σ₁) :=
  ⟨1, fun _ hx ↦ (one_lt_of_mem_pisotSet hx).le⟩

end Discreteness

section RationalAndRankOne

private lemma subsingleton_infinitePlace_rat : Subsingleton (InfinitePlace ℚ) := by
  refine ⟨fun w₁ w₂ ↦ ?_⟩
  rw [← InfinitePlace.mk_embedding w₁, ← InfinitePlace.mk_embedding w₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma isIntegral_int_map_ringHom {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  refine ⟨p, hp_monic, ?_⟩
  rw [← map_zero f, ← hp_eval, Polynomial.hom_eval₂ p (algebraMap ℤ A) f x,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

/-- Over `ℚ` with its canonical embedding into `ℝ`, `\wp_ℚ` consists of the integers `n ≥ 2`. -/
theorem pisotSet_rat :
    pisotSet ℚ (algebraMap ℚ ℝ) = {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) = x} := by
  ext x
  rw [mem_pisotSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl, hpis, _⟩
    have hint_rat : IsIntegral ℤ q :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).mp hpis.isIntegral
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
    have hm_real : (m : ℝ) = algebraMap ℚ ℝ q := by
      have : ((m : ℚ) : ℝ) = (q : ℝ) := congrArg (algebraMap ℚ ℝ) hm
      simpa using this
    rw [← hm_real] at hpis ⊢
    have h2 : (2 : ℤ) ≤ m := TauCeti.isPisot_intCast_iff.mp hpis
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
    exact ⟨n, TauCeti.isPisot_natCast_iff.mp hpis, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(n : ℚ), by simp, TauCeti.isPisot_natCast_iff.mpr hn, Subsingleton.elim _ _⟩

/-- Over `ℚ` with its canonical embedding into `ℝ`, `\wp_ℚ^{(\epsilon)}` consists of the integers
`n ≥ 2` for every `ε : ℝ`. -/
theorem epsPisotSet_rat (ε : ℝ) :
    epsPisotSet ℚ (algebraMap ℚ ℝ) ε = {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) = x} := by
  ext x
  rw [mem_epsPisotSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, rfl, h1, _, _⟩
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp θ.2
    have hm_eq : (θ : ℚ) = (m : ℚ) := hm.symm
    have h1_m : (1 : ℝ) < (m : ℝ) := by simpa [hm_eq] using h1
    have h2 : (2 : ℤ) ≤ m := by
      have : (1 : ℤ) < m := by exact_mod_cast h1_m
      omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
    exact ⟨n, by omega, by simp [hm_eq]⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨(n : ℚ), isIntegral_natCast n⟩, ?_, by exact_mod_cast hn, fun w hw ↦ ?_,
      Subsingleton.elim _ _⟩
    · change algebraMap ℚ ℝ (n : ℚ) = (n : ℝ)
      simp
    · exact False.elim (hw (subsingleton_infinitePlace_rat.elim w _))

/-- Over `ℚ` with its canonical embedding into `ℝ`, `E_ℚ` consists of the positive integers
`n ≥ 1`. -/
theorem pisotDiffCandidates_rat :
    pisotDiffCandidates ℚ (algebraMap ℚ ℝ) = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = x} := by
  ext x
  rw [mem_pisotDiffCandidates_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨β, rfl, hpos, _⟩
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp β.2
    have hm_eq : (β : ℚ) = (m : ℚ) := hm.symm
    have hpos_m : (0 : ℤ) < m := by
      rw [hm_eq, map_intCast] at hpos
      exact Int.cast_pos.mp hpos
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos_m.le
    exact ⟨n, by omega, by simp [hm_eq]⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨(n : ℚ), isIntegral_natCast n⟩, ?_, by positivity, fun w hw ↦ ?_⟩
    · change algebraMap ℚ ℝ (n : ℚ) = (n : ℝ)
      simp
    · exact False.elim (hw (subsingleton_infinitePlace_rat.elim w _))

/-- A degree-`1` number field is canonically ring-isomorphic to `ℚ` via `algebraMap ℚ K`. -/
noncomputable def ringEquivRatOfFinrankEqOne {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) : ℚ ≃+* K :=
  RingEquiv.ofBijective (algebraMap ℚ K)
    ⟨(algebraMap ℚ K).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap ℚ K) (by rw [Module.finrank_self, hd])).mp
        (algebraMap ℚ K).injective⟩

/-- For a degree-`1` real number field `(K, σ₁)`, `pisotSet K σ₁` coincides with `\wp_ℚ`. -/
theorem pisotSet_eq_rat_of_finrank_eq_one {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ)
    (hd : Module.finrank ℚ K = 1) :
    pisotSet K σ₁ = pisotSet ℚ (algebraMap ℚ ℝ) := by
  let e := ringEquivRatOfFinrankEqOne hd
  have hσ : ∀ q : ℚ, σ₁ (e q) = algebraMap ℚ ℝ q := fun q ↦ by
    change (σ₁.comp (algebraMap ℚ K)) q = algebraMap ℚ ℝ q
    rw [Subsingleton.elim (σ₁.comp (algebraMap ℚ K)) (algebraMap ℚ ℝ)]
  ext x
  simp only [mem_pisotSet_iff]
  refine ⟨fun ⟨θ, hθ, hpis, _⟩ ↦ ⟨e.symm θ, ?_, hpis, Subsingleton.elim _ _⟩,
    fun ⟨q, hq, hpis, _⟩ ↦ ⟨e q, ?_, hpis, ?_⟩⟩
  · rw [← hσ, e.apply_symm_apply, hθ]
  · rw [hσ, hq]
  · rw [eq_top_iff]
    intro z _
    have hz : e (e.symm z) = z := e.apply_symm_apply z
    rw [← hz]
    exact (ℚ⟮e q⟯).algebraMap_mem (e.symm z)

/-- For a degree-`1` real number field `(K, σ₁)`, `epsPisotSet K σ₁ ε` coincides with
`\wp_ℚ^{(\epsilon)}`. -/
theorem epsPisotSet_eq_rat_of_finrank_eq_one {K : Type*} [Field K] [NumberField K] (σ₁ : K →+* ℝ)
    (hd : Module.finrank ℚ K = 1) (ε : ℝ) :
    epsPisotSet K σ₁ ε = epsPisotSet ℚ (algebraMap ℚ ℝ) ε := by
  let e := ringEquivRatOfFinrankEqOne hd
  have hσ : ∀ q : ℚ, σ₁ (e q) = algebraMap ℚ ℝ q := fun q ↦ by
    change (σ₁.comp (algebraMap ℚ K)) q = algebraMap ℚ ℝ q
    rw [Subsingleton.elim (σ₁.comp (algebraMap ℚ K)) (algebraMap ℚ ℝ)]
  have hsub : Subsingleton (InfinitePlace K) := by
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    rw [← InfinitePlace.mk_embedding w₁, ← InfinitePlace.mk_embedding w₂]
    congr 1
    ext z
    obtain ⟨q, rfl⟩ := e.surjective z
    change (w₁.embedding.comp (algebraMap ℚ K)) q = (w₂.embedding.comp (algebraMap ℚ K)) q
    rw [Subsingleton.elim (w₁.embedding.comp (algebraMap ℚ K))
      (w₂.embedding.comp (algebraMap ℚ K))]
  ext x
  simp only [mem_epsPisotSet_iff]
  refine ⟨fun ⟨θ, hθ, h1, _, _⟩ ↦ ?_, fun ⟨θ, hθ, h1, _, _⟩ ↦ ?_⟩
  · refine ⟨⟨e.symm (θ : K), isIntegral_int_map_ringHom (e.symm : K →+* ℚ) θ.2⟩, ?_, h1,
      fun w hw ↦ False.elim (hw (subsingleton_infinitePlace_rat.elim w _)),
      Subsingleton.elim _ _⟩
    change algebraMap ℚ ℝ (e.symm (θ : K)) = x
    rw [← hσ, e.apply_symm_apply, hθ]
  · refine ⟨⟨e (θ : ℚ), isIntegral_int_map_ringHom (e : ℚ →+* K) θ.2⟩, ?_, h1,
      fun w hw ↦ False.elim (hw (hsub.elim w _)), ?_⟩
    · change σ₁ (e (θ : ℚ)) = x
      rw [hσ, hθ]
    · rw [eq_top_iff]
      intro z _
      obtain ⟨q, rfl⟩ := e.surjective z
      exact (ℚ⟮e (θ : ℚ)⟯).algebraMap_mem q

/-- For a degree-`1` real number field `(K, σ₁)`, `pisotDiffCandidates K σ₁` coincides with
`E_ℚ`. -/
theorem pisotDiffCandidates_eq_rat_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    (σ₁ : K →+* ℝ) (hd : Module.finrank ℚ K = 1) :
    pisotDiffCandidates K σ₁ = pisotDiffCandidates ℚ (algebraMap ℚ ℝ) := by
  let e := ringEquivRatOfFinrankEqOne hd
  have hσ : ∀ q : ℚ, σ₁ (e q) = algebraMap ℚ ℝ q := fun q ↦ by
    change (σ₁.comp (algebraMap ℚ K)) q = algebraMap ℚ ℝ q
    rw [Subsingleton.elim (σ₁.comp (algebraMap ℚ K)) (algebraMap ℚ ℝ)]
  have hsub : Subsingleton (InfinitePlace K) := by
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    rw [← InfinitePlace.mk_embedding w₁, ← InfinitePlace.mk_embedding w₂]
    congr 1
    ext z
    obtain ⟨q, rfl⟩ := e.surjective z
    change (w₁.embedding.comp (algebraMap ℚ K)) q = (w₂.embedding.comp (algebraMap ℚ K)) q
    rw [Subsingleton.elim (w₁.embedding.comp (algebraMap ℚ K))
      (w₂.embedding.comp (algebraMap ℚ K))]
  ext x
  simp only [mem_pisotDiffCandidates_iff]
  refine ⟨fun ⟨β, hβ, hpos, _⟩ ↦ ?_, fun ⟨β, hβ, hpos, _⟩ ↦ ?_⟩
  · refine ⟨⟨e.symm (β : K), isIntegral_int_map_ringHom (e.symm : K →+* ℚ) β.2⟩, ?_, hpos,
      fun w hw ↦ False.elim (hw (subsingleton_infinitePlace_rat.elim w _))⟩
    change algebraMap ℚ ℝ (e.symm (β : K)) = x
    rw [← hσ, e.apply_symm_apply, hβ]
  · refine ⟨⟨e (β : ℚ), isIntegral_int_map_ringHom (e : ℚ →+* K) β.2⟩, ?_, hpos,
      fun w hw ↦ False.elim (hw (hsub.elim w _))⟩
    change σ₁ (e (β : ℚ)) = x
    rw [hσ, hβ]

end RationalAndRankOne

end Papers.arxiv_2503_21028

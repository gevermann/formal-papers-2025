module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14813.MarkedAmalgam

/-!
# Marked Classes of $\delta$-Hyperbolic Spaces and Inductive Amalgamation Closure

Formalizes Definition 3.13 and Theorem 3.14 of Katrin Tent, *On universal-homogeneous hyperbolic
graphs
and spaces and their isometry groups* (`arXiv:2502.14813`), building the inductive canonical
amalgamation closure `markedDeltaClosureClass δ C₀`, proving it is a marked Fraïssé class, and
constructing the unique $\delta$-hyperbolic marked Fraïssé limit `markedHyperbolicLimit hC₀`.

## Main declarations

- `IsMarkedDeltaClass`, `IsMarkedDeltaClass.of_finite`
- `markedDeltaClosureClass`, `subset_markedDeltaClosureClass`, `mem_markedDeltaClosureClass_of_iso`
- `canonicalAmalgamMarkedCongr`, `canonicalAmalgamMarked_mem_markedDeltaClosureClass`
- `finite_of_mem_markedDeltaClosureClass`, `finite_distinguished_markedHyperbolicLimit`
- `isMarkedFraisse_markedDeltaClosureClass`,
  `isMarkedFraisseLimit_deltaHyperbolic_of_amalgam_closed`
- `markedHyperbolicLimit`, `exists_markedHyperbolicLimit_of_markedDeltaClass`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{def:marked delta class}`, `\label{thm:amalgamation works}`.

## Formalization Notes

See `README.md#formalization-notes` regarding `IsMarkedDeltaClass.countable_emb` for infinite
members (automatic for finite spaces via `IsMarkedDeltaClass.of_finite`).
-/

public section

open Function Metric Set

namespace Papers.arxiv_2502_14813

universe u

section MarkedDeltaClass

/-- A *marked class of $\delta$-hyperbolic spaces*: a nonempty
essentially countable class `C₀` of Gromov $\delta$-hyperbolic marked metric spaces ($\delta \ge 0$)
in which `Set.univ` is distinguished, every distinguished subset is $\delta$-closed, every member
contains at least one distinguished singleton, and distinguished restrictions admit countably many
marked embeddings into members of `C₀`. -/
structure IsMarkedDeltaClass (δ : ℝ) (C₀ : Set MarkedMetricSpace.{u}) : Prop where
  /-- The hyperbolicity constant is nonnegative. -/
  nonneg : 0 ≤ δ
  /-- The class is nonempty. -/
  nonempty : C₀.Nonempty
  /-- The class is essentially countable up to marked isomorphism. -/
  essentiallyCountable : MarkedMetricClass.IsEssentiallyCountable C₀
  /-- Every space in `C₀` is Gromov $\delta$-hyperbolic. -/
  deltaHyperbolic : ∀ M ∈ C₀, Metric.IsDeltaHyperbolic M δ
  /-- Every space in `C₀` has `Set.univ` distinguished. -/
  univ_mem : ∀ M ∈ C₀, Set.univ ∈ M.distinguished
  /-- Every distinguished subset of every space in `C₀` is $\delta$-closed. -/
  all_deltaClosed : ∀ M ∈ C₀, ∀ S ∈ M.distinguished, IsDeltaClosed δ S
  /-- Every space in `C₀` contains at least one distinguished singleton. -/
  exists_singleton : ∀ M ∈ C₀, ∃ x : M, ({x} : Set M) ∈ M.distinguished
  /-- Distinguished restrictions in `C₀` admit countably many marked embeddings into `C₀`. -/
  countable_emb : ∀ A ∈ C₀, ∀ B ∈ C₀, ∀ (S : Set A) (hS : S ∈ A.distinguished),
    Countable (MarkedMetricEmb (A.restrict S hS) B)

/-- Convenience constructor for `IsMarkedDeltaClass` when every space in `C₀` is finite. -/
theorem IsMarkedDeltaClass.of_finite {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hδ : 0 ≤ δ) (hne : C₀.Nonempty)
    (hEC : MarkedMetricClass.IsEssentiallyCountable C₀)
    (hfin : ∀ M ∈ C₀, Finite M)
    (hhyp : ∀ M ∈ C₀, Metric.IsDeltaHyperbolic M δ)
    (huniv : ∀ M ∈ C₀, Set.univ ∈ M.distinguished)
    (hdc : ∀ M ∈ C₀, ∀ S ∈ M.distinguished, IsDeltaClosed δ S)
    (hsingle : ∀ M ∈ C₀, ∃ x : M, ({x} : Set M) ∈ M.distinguished) :
    IsMarkedDeltaClass δ C₀ where
  nonneg := hδ
  nonempty := hne
  essentiallyCountable := hEC
  deltaHyperbolic := hhyp
  univ_mem := huniv
  all_deltaClosed := hdc
  exists_singleton := hsingle
  countable_emb A hA B hB S hS := by
    have _ : Finite A := hfin A hA; have _ : Finite B := hfin B hB
    have _ : Finite (A.restrict S hS) := Subtype.finite
    have _ : Finite (MarkedMetricEmb (A.restrict S hS) B) :=
      Finite.of_injective _ DFunLike.coe_injective
    infer_instance

private def restrictUnivIso (M : MarkedMetricSpace.{u})
    (hUniv : Set.univ ∈ M.distinguished) :
    MarkedMetricIso M (M.restrict Set.univ hUniv) where
  toIsometryEquiv :=
    { toFun := fun x ↦ ⟨x, trivial⟩, invFun := fun y ↦ y.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  map_distinguished_iff S := by
    let f : M → M.restrict Set.univ hUniv := fun x ↦ ⟨x, trivial⟩
    change ((↑) : ↥(Set.univ : Set M) → M) '' (f '' S) ∈ M.distinguished ↔ S ∈ M.distinguished
    have hEq : ((↑) : ↥(Set.univ : Set M) → M) '' (f '' S) = S := by
      ext x
      refine ⟨?_, fun hx ↦ ⟨⟨x, trivial⟩, ⟨x, hx, rfl⟩, rfl⟩⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
    rw [hEq]

private lemma mem_of_mem_coe_image {X : Type*} {S : Set X} {T : Set S} {z : X}
    (hz : z ∈ ((↑) : S → X) '' T) : z ∈ S :=
  let ⟨s, _, hs⟩ := hz; hs ▸ s.2

private noncomputable def restrictRestrictIso (M : MarkedMetricSpace.{u}) {S : Set M}
    (hS : S ∈ M.distinguished) {T : Set (M.restrict S hS)}
    (hT : T ∈ (M.restrict S hS).distinguished) :
    MarkedMetricIso ((M.restrict S hS).restrict T hT)
      (M.restrict (((↑) : S → M) '' T) hT) where
  toIsometryEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, mem_of_mem_coe_image y.2⟩, by
          rcases y.2 with ⟨s, hsT, hsy⟩
          have hs' : s = ⟨y.1, mem_of_mem_coe_image y.2⟩ := Subtype.ext hsy
          exact hs' ▸ hsT⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  map_distinguished_iff U := by
    let f : (M.restrict S hS).restrict T hT → M.restrict (((↑) : S → M) '' T) hT :=
      fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
    change ((↑) : ↥(((↑) : S → M) '' T) → M) '' (f '' U) ∈ M.distinguished ↔
      ((↑) : S → M) '' (((↑) : T → M.restrict S hS) '' U) ∈ M.distinguished
    have hEq : ((↑) : ↥(((↑) : S → M) '' T) → M) '' (f '' U) =
        ((↑) : S → M) '' (((↑) : T → M.restrict S hS) '' U) := by
      ext z; simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hEq]

private noncomputable def markedDeltaSkeleton (C₀ : Set MarkedMetricSpace.{u}) :
    Set MarkedMetricSpace.{u} :=
  @dite _ (MarkedMetricClass.IsEssentiallyCountable C₀) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ C₀)

private noncomputable def closureStage (δ : ℝ)
    (C₀ : Set MarkedMetricSpace.{u}) : ℕ → Set MarkedMetricSpace.{u}
  | 0 => markedDeltaSkeleton C₀ ∪
      {N | ∃ M ∈ markedDeltaSkeleton C₀, ∃ (S : Set M) (hS : S ∈ M.distinguished),
        N = M.restrict S hS}
  | n + 1 =>
    closureStage δ C₀ n ∪
      {N | ∃ A ∈ closureStage δ C₀ n, ∃ B₁ ∈ closureStage δ C₀ n, ∃ B₂ ∈ closureStage δ C₀ n,
        ∃ (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
          (hA₁ : IsDeltaClosed δ (Set.range i₁))
          (hA₂ : IsDeltaClosed δ (Set.range i₂)),
          N = canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ ∨
            ∃ (S : Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂))
              (hS : S ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished),
              N = (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).restrict S hS}

private lemma closureStage_mono (δ : ℝ) (C₀ : Set MarkedMetricSpace.{u}) :
    Monotone (closureStage δ C₀) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

/-- The isomorphism-closed inductive amalgam-and-restriction closure of a marked $\delta$-hyperbolic
class `C₀`, obtained by iteratively forming `canonicalAmalgamMarked` and distinguished restrictions
over a countable skeleton of `C₀` and closing under marked isomorphisms. -/
def markedDeltaClosureClass (δ : ℝ) (C₀ : Set MarkedMetricSpace.{u}) :
    Set MarkedMetricSpace.{u} :=
  {M | ∃ n : ℕ, ∃ N ∈ closureStage δ C₀ n, Nonempty (MarkedMetricIso M N)}

private lemma mem_markedDeltaClosureClass_iff {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    {M : MarkedMetricSpace.{u}} :
    M ∈ markedDeltaClosureClass δ C₀ ↔
      ∃ n : ℕ, ∃ N ∈ closureStage δ C₀ n, Nonempty (MarkedMetricIso M N) := Iff.rfl

private lemma skeleton_spec {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) :
    markedDeltaSkeleton C₀ ⊆ C₀ ∧ (markedDeltaSkeleton C₀).Countable ∧
      ∀ M ∈ C₀, ∃ N ∈ markedDeltaSkeleton C₀, Nonempty (MarkedMetricIso M N) := by
  have hEq : markedDeltaSkeleton C₀ = hC₀.essentiallyCountable.choose :=
    dite_eq_left hC₀.essentiallyCountable
  rw [hEq]; exact hC₀.essentiallyCountable.choose_spec

private lemma closureStage_restrict {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}} :
    ∀ {n : ℕ} {N : MarkedMetricSpace.{u}}, N ∈ closureStage δ C₀ n →
      ∀ (T : Set N) (hT : T ∈ N.distinguished),
        ∃ N' ∈ closureStage δ C₀ n, Nonempty (MarkedMetricIso (N.restrict T hT) N')
  | 0, N, Or.inl hN, T, hT => ⟨N.restrict T hT, Or.inr ⟨N, hN, T, hT, rfl⟩, ⟨.refl _⟩⟩
  | 0, _, Or.inr ⟨M, hM, S, hS, rfl⟩, T, hT =>
    ⟨M.restrict _ hT, Or.inr ⟨M, hM, _, hT, rfl⟩, ⟨restrictRestrictIso M hS hT⟩⟩
  | n + 1, N, Or.inl hN, T, hT => by
    obtain ⟨N', hN', hIso⟩ := closureStage_restrict hN T hT
    exact ⟨N', Or.inl hN', hIso⟩
  | n + 1, _, Or.inr ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, Or.inl rfl⟩, T, hT =>
    ⟨_, Or.inr ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, Or.inr ⟨T, hT, rfl⟩⟩, ⟨.refl _⟩⟩
  | n + 1, _, Or.inr ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, Or.inr ⟨S, hS, rfl⟩⟩, T, hT =>
    ⟨_, Or.inr ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, Or.inr ⟨_, hT, rfl⟩⟩,
      ⟨restrictRestrictIso _ hS hT⟩⟩

private lemma isDeltaClosed_restrict_of_all {X : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc : ∀ A ∈ X.distinguished, IsDeltaClosed δ A)
    (S : Set X) (hS : S ∈ X.distinguished) :
    ∀ T ∈ (X.restrict S hS).distinguished, IsDeltaClosed δ T := fun T hT ↦ by
  have hPre : ((↑) : S → X) ⁻¹' (((↑) : S → X) '' T) = T :=
    Set.preimage_image_eq T Subtype.val_injective
  exact hPre ▸ (hdc _ hT).of_subset (Subtype.coe_image_subset S T)

private lemma closureStage_invariants {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) :
    ∀ n : ℕ, ∀ N ∈ closureStage δ C₀ n,
      Metric.IsDeltaHyperbolic N δ ∧ Set.univ ∈ N.distinguished ∧
      (∀ T ∈ N.distinguished, IsDeltaClosed δ T)
  | 0, M, Or.inl hM =>
    let hM₀ := (skeleton_spec hC₀).1 hM
    ⟨hC₀.deltaHyperbolic M hM₀, hC₀.univ_mem M hM₀, hC₀.all_deltaClosed M hM₀⟩
  | 0, _, Or.inr ⟨M, hM, S, hS, rfl⟩ =>
    have hM₀ := (skeleton_spec hC₀).1 hM
    ⟨(hC₀.deltaHyperbolic M hM₀).subtype S, M.univ_mem_restrict S hS,
      isDeltaClosed_restrict_of_all (hC₀.all_deltaClosed M hM₀) S hS⟩
  | n + 1, N, Or.inl hN => closureStage_invariants hC₀ n N hN
  | n + 1, _, Or.inr ⟨_, _, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, hD⟩ => by
    obtain ⟨hhyp₁, huniv₁, _⟩ := closureStage_invariants hC₀ n B₁ hB₁
    obtain ⟨hhyp₂, huniv₂, _⟩ := closureStage_invariants hC₀ n B₂ hB₂
    rcases hD with rfl | ⟨S, hS, rfl⟩
    · exact ⟨isDeltaHyperbolic_canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ hhyp₁ hhyp₂,
        univ_mem_canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ huniv₁ huniv₂,
        canonicalAmalgamMarked_all_deltaClosed i₁ i₂ hA₁ hA₂⟩
    · exact ⟨(isDeltaHyperbolic_canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ hhyp₁ hhyp₂).subtype S,
        MarkedMetricSpace.univ_mem_restrict _ S hS,
        isDeltaClosed_restrict_of_all
          (canonicalAmalgamMarked_all_deltaClosed i₁ i₂ hA₁ hA₂) S hS⟩

private lemma countable_emb_congr {M M' N N' : MarkedMetricSpace.{u}}
    (hUnivM : Set.univ ∈ M.distinguished)
    (φ : MarkedMetricIso M M') (ψ : MarkedMetricIso N N')
    (h : Countable (MarkedMetricEmb M' N')) :
    Countable (MarkedMetricEmb M N) := by
  have _ := h
  have hUnivM' : Set.univ ∈ M'.distinguished := by
    have h' := (φ.image_mem_distinguished_iff Set.univ).mpr hUnivM
    rwa [Set.image_univ, φ.surjective.range_eq] at h'
  have hinj : Injective (fun f : MarkedMetricEmb M N ↦
      ψ.compEmb (f.comp (φ.symm.toEmb hUnivM'))) := fun f g hfg ↦ by
    ext x
    have hx := DFunLike.congr_fun hfg (φ x)
    simp only [MarkedMetricIso.compEmb_apply, MarkedMetricEmb.comp_apply,
      MarkedMetricIso.toEmb_apply, MarkedMetricIso.symm_apply_apply] at hx
    exact ψ.injective hx
  exact hinj.countable

private lemma countable_emb_restrict_comp {A D : MarkedMetricSpace.{u}}
    (hcnt : Countable (MarkedMetricEmb A D))
    (S : Set D) (hS : S ∈ D.distinguished) :
    Countable (MarkedMetricEmb A (D.restrict S hS)) := by
  have _ := hcnt
  have hinj : Injective (fun f : MarkedMetricEmb A (D.restrict S hS) ↦
      (D.restrictEmb S hS).comp f) := fun f g hfg ↦ by
    ext x; exact Subtype.ext (DFunLike.congr_fun hfg x)
  exact hinj.countable

private lemma closureStage_countable_emb {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) :
    ∀ n m : ℕ, ∀ A ∈ closureStage δ C₀ n, ∀ B ∈ closureStage δ C₀ m,
      Countable (MarkedMetricEmb A B) := by
  intro n m
  induction n generalizing m with
  | zero =>
    have hBase : ∀ (M₁ : MarkedMetricSpace.{u}), M₁ ∈ markedDeltaSkeleton C₀ →
        ∀ (S₁ : Set M₁) (hS₁ : S₁ ∈ M₁.distinguished),
        ∀ B ∈ closureStage δ C₀ m, Countable (MarkedMetricEmb (M₁.restrict S₁ hS₁) B) := by
      intro M₁ hM₁ S₁ hS₁
      induction m generalizing S₁ with
      | zero =>
        rintro B (hB | ⟨M₂, hM₂, S₂, hS₂, rfl⟩)
        · exact hC₀.countable_emb M₁ ((skeleton_spec hC₀).1 hM₁)
            B ((skeleton_spec hC₀).1 hB) S₁ hS₁
        · exact countable_emb_restrict_comp
            (hC₀.countable_emb M₁ ((skeleton_spec hC₀).1 hM₁)
              M₂ ((skeleton_spec hC₀).1 hM₂) S₁ hS₁)
            S₂ hS₂
      | succ m ihm =>
        rintro B (hB | ⟨_, _, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, hD⟩)
        · exact ihm S₁ hS₁ B hB
        · obtain ⟨_, huniv₁, hdc₁⟩ := closureStage_invariants hC₀ m B₁ hB₁
          obtain ⟨_, huniv₂, hdc₂⟩ := closureStage_invariants hC₀ m B₂ hB₂
          have hcntD := countable_emb_canonicalAmalgamMarked_right i₁ i₂ hA₁ hA₂
            huniv₁ hdc₁ huniv₂ hdc₂
            (fun T hT ↦ countable_emb_congr (MarkedMetricSpace.univ_mem_restrict _ _ _)
              (restrictRestrictIso M₁ hS₁ hT) (.refl B₁) (ihm _ hT B₁ hB₁))
            (fun T hT ↦ countable_emb_congr (MarkedMetricSpace.univ_mem_restrict _ _ _)
              (restrictRestrictIso M₁ hS₁ hT) (.refl B₂) (ihm _ hT B₂ hB₂))
          rcases hD with rfl | ⟨S, hS, rfl⟩
          · exact hcntD
          · exact countable_emb_restrict_comp hcntD S hS
    rintro A (hA | ⟨M₁, hM₁, S₁, hS₁, rfl⟩) B hB
    · have hUniv := hC₀.univ_mem A ((skeleton_spec hC₀).1 hA)
      exact countable_emb_congr hUniv (restrictUnivIso A hUniv) (.refl B)
        (hBase A hA Set.univ hUniv B hB)
    · exact hBase M₁ hM₁ S₁ hS₁ B hB
  | succ n ihn =>
    rintro A (hA | ⟨_, _, A₁, hA₁, A₂, hA₂, i₁, i₂, hX₁, hX₂, hD⟩) B hB
    · exact ihn m A hA B hB
    · obtain ⟨_, huniv₁, hdc₁⟩ := closureStage_invariants hC₀ n A₁ hA₁
      obtain ⟨_, huniv₂, hdc₂⟩ := closureStage_invariants hC₀ n A₂ hA₂
      rcases hD with rfl | ⟨S, hS, rfl⟩
      · exact countable_emb_canonicalAmalgamMarked_left i₁ i₂ hX₁ hX₂ huniv₁ hdc₁ huniv₂ hdc₂
          (ihn m A₁ hA₁ B hB) (ihn m A₂ hA₂ B hB)
      · exact countable_emb_canonicalAmalgamMarked_restrict_left i₁ i₂ hX₁ hX₂
          huniv₁ hdc₁ huniv₂ hdc₂ S hS
          (fun T hT ↦ by
            obtain ⟨A₁', hA₁', ⟨φ⟩⟩ := closureStage_restrict hA₁ T hT
            exact countable_emb_congr (A₁.univ_mem_restrict T hT) φ (.refl B)
              (ihn m A₁' hA₁' B hB))
          (fun T hT ↦ by
            obtain ⟨A₂', hA₂', ⟨φ⟩⟩ := closureStage_restrict hA₂ T hT
            exact countable_emb_congr (A₂.univ_mem_restrict T hT) φ (.refl B)
              (ihn m A₂' hA₂' B hB))

private lemma closureStage_countable {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) : ∀ n : ℕ, (closureStage δ C₀ n).Countable
  | 0 => by
    classical
    have hcnt0 := (skeleton_spec hC₀).2.1
    have _ : Countable (markedDeltaSkeleton C₀) := Set.countable_coe_iff.mpr hcnt0
    have _ : ∀ M : markedDeltaSkeleton C₀, Countable M.1.distinguished := fun M ↦
      Set.countable_coe_iff.mpr M.1.countable_distinguished
    let Idx := Σ M : markedDeltaSkeleton C₀, M.1.distinguished
    refine hcnt0.union ((Set.countable_range (fun p : Idx ↦ p.1.1.restrict p.2.1 p.2.2)).mono ?_)
    rintro _ ⟨M, hM, S, hS, rfl⟩; exact ⟨⟨⟨M, hM⟩, ⟨S, hS⟩⟩, rfl⟩
  | n + 1 => by
    classical
    have hcnt := closureStage_countable hC₀ n
    have _ : Countable (closureStage δ C₀ n) := Set.countable_coe_iff.mpr hcnt
    let Tup := Σ (A B₁ B₂ : closureStage δ C₀ n),
      MarkedMetricEmb A.1 B₁.1 × MarkedMetricEmb A.1 B₂.1
    have _ : ∀ A B : closureStage δ C₀ n, Countable (MarkedMetricEmb A.1 B.1) :=
      fun A B ↦ closureStage_countable_emb hC₀ n n A.1 A.2 B.1 B.2
    have _ : Countable Tup := inferInstance
    let f : Tup → Set MarkedMetricSpace.{u} := fun ⟨_, _, _, i₁, i₂⟩ ↦
      {N | ∃ (hA₁ : IsDeltaClosed δ (Set.range i₁))
             (hA₂ : IsDeltaClosed δ (Set.range i₂)),
             N = canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ ∨
               ∃ (S : Set (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂))
                 (hS : S ∈ (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).distinguished),
                 N = (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂).restrict S hS}
    have hf_cnt : ∀ p : Tup, (f p).Countable := by
      rintro ⟨_, _, _, i₁, i₂⟩
      by_cases h : (∃ (hA₁ : IsDeltaClosed δ (Set.range i₁))
          (hA₂ : IsDeltaClosed δ (Set.range i₂)), True)
      · obtain ⟨hA₁, hA₂, -⟩ := h
        let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
        have _ : Countable D.distinguished := Set.countable_coe_iff.mpr D.countable_distinguished
        refine ((Set.countable_singleton D).union
          (Set.countable_range (fun S : D.distinguished ↦ D.restrict S.1 S.2))).mono ?_
        rintro _ ⟨_, _, rfl | ⟨S, hS, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨S, hS⟩, rfl⟩
      · exact Set.countable_empty.mono fun _ ⟨hA₁, hA₂, _⟩ ↦ h ⟨hA₁, hA₂, trivial⟩
    refine hcnt.union ((Set.countable_iUnion hf_cnt).mono ?_)
    rintro _ ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, hD⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨A, hA⟩, ⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, i₁, i₂⟩, hA₁, hA₂, hD⟩

/-- Every space in the original class `C₀` belongs to `markedDeltaClosureClass δ C₀`. -/
theorem subset_markedDeltaClosureClass {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) : C₀ ⊆ markedDeltaClosureClass δ C₀ := fun M hM ↦
  let ⟨N, hN, hφ⟩ := (skeleton_spec hC₀).2.2 M hM
  mem_markedDeltaClosureClass_iff.mpr ⟨0, N, Or.inl hN, hφ⟩

/-- `markedDeltaClosureClass δ C₀` is closed under marked metric isomorphisms. -/
theorem mem_markedDeltaClosureClass_of_iso {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    {M N : MarkedMetricSpace.{u}} (hM : M ∈ markedDeltaClosureClass δ C₀)
    (φ : MarkedMetricIso M N) : N ∈ markedDeltaClosureClass δ C₀ := by
  rcases mem_markedDeltaClosureClass_iff.mp hM with ⟨n, A, hA, ⟨ψ⟩⟩
  exact mem_markedDeltaClosureClass_iff.mpr ⟨n, A, hA, ⟨φ.symm.trans ψ⟩⟩

private lemma closureStage_finite {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) (hfin : ∀ M ∈ C₀, Finite M) :
    ∀ n : ℕ, ∀ N ∈ closureStage δ C₀ n, Finite N
  | 0, M, Or.inl hM => hfin M ((skeleton_spec hC₀).1 hM)
  | 0, _, Or.inr ⟨M, hM, S, _, rfl⟩ => by
    have _ : Finite M := hfin M ((skeleton_spec hC₀).1 hM)
    exact Subtype.finite
  | n + 1, N, Or.inl hN => closureStage_finite hC₀ hfin n N hN
  | n + 1, _, Or.inr ⟨_, _, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, hD⟩ => by
    have _ : Finite B₁ := closureStage_finite hC₀ hfin n B₁ hB₁
    have _ : Finite B₂ := closureStage_finite hC₀ hfin n B₂ hB₂
    have hFinD : Finite (CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) := inferInstance
    have hFinD' : Finite (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂) := hFinD
    rcases hD with rfl | ⟨S, hS, rfl⟩
    · exact hFinD'
    · have _ := hFinD'; exact Subtype.finite

/-- If every space in `C₀` is finite, then every space in `markedDeltaClosureClass δ C₀` is
finite. -/
theorem finite_of_mem_markedDeltaClosureClass {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) (hfin : ∀ M ∈ C₀, Finite M)
    {M : MarkedMetricSpace.{u}} (hM : M ∈ markedDeltaClosureClass δ C₀) : Finite M := by
  rcases mem_markedDeltaClosureClass_iff.mp hM with ⟨n, N, hN, ⟨φ⟩⟩
  have _ : Finite N := closureStage_finite hC₀ hfin n N hN
  exact Finite.of_equiv N φ.toIsometryEquiv.toEquiv.symm

private lemma closureClass_invariants {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) {M : MarkedMetricSpace.{u}}
    (hM : M ∈ markedDeltaClosureClass δ C₀) :
    Metric.IsDeltaHyperbolic M δ ∧ Set.univ ∈ M.distinguished ∧
    (∀ S ∈ M.distinguished, IsDeltaClosed δ S) := by
  rcases mem_markedDeltaClosureClass_iff.mp hM with ⟨n, N, hN, ⟨φ⟩⟩
  obtain ⟨hhypN, _, hdcN⟩ := closureStage_invariants hC₀ n N hN
  refine ⟨φ.isometry.isDeltaHyperbolic hhypN,
    (φ.image_mem_distinguished_iff Set.univ).mp
      (by rwa [Set.image_univ, φ.surjective.range_eq]),
    fun S hS ↦ (isDeltaClosed_image_isometryEquiv_iff φ.toIsometryEquiv).mp
      (hdcN _ ((φ.image_mem_distinguished_iff S).mpr hS))⟩

private lemma closureStage_exists_singleton_ext {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) :
    ∀ {n : ℕ} {N : MarkedMetricSpace.{u}}, N ∈ closureStage δ C₀ n →
      ∃ (m : ℕ) (P : MarkedMetricSpace.{u}) (_ : P ∈ closureStage δ C₀ m)
        (x : P), ({x} : Set P) ∈ P.distinguished ∧ Nonempty (MarkedMetricEmb N P)
  | 0, M, Or.inl hM => by
    obtain ⟨x, hx⟩ := hC₀.exists_singleton M ((skeleton_spec hC₀).1 hM)
    exact ⟨0, M, Or.inl hM, x, hx,
      ⟨MarkedMetricEmb.id (hC₀.univ_mem M ((skeleton_spec hC₀).1 hM))⟩⟩
  | 0, _, Or.inr ⟨M, hM, S, hS, rfl⟩ => by
    obtain ⟨x, hx⟩ := hC₀.exists_singleton M ((skeleton_spec hC₀).1 hM)
    exact ⟨0, M, Or.inl hM, x, hx, ⟨M.restrictEmb S hS⟩⟩
  | n + 1, N, Or.inl hN => closureStage_exists_singleton_ext hC₀ hN
  | n + 1, _, Or.inr ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, hD⟩ => by
    obtain ⟨m, P₁, hP₁, x₁, hx₁, ⟨e₁⟩⟩ := closureStage_exists_singleton_ext hC₀ hB₁
    obtain ⟨_, huniv₁, hdc₁⟩ := closureStage_invariants hC₀ n B₁ hB₁
    obtain ⟨_, huniv₂, _⟩ := closureStage_invariants hC₀ n B₂ hB₂
    obtain ⟨_, _, hdcP⟩ := closureStage_invariants hC₀ m P₁ hP₁
    let D := canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
    have hD_stage : D ∈ closureStage δ C₀ (n + 1) :=
      Or.inr ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, Or.inl rfl⟩
    let k₁ := canonicalAmalgamMarkedInl i₁ i₂ hA₁ hA₂ huniv₁ hdc₁
    have hk₁_dc : IsDeltaClosed δ (Set.range k₁) :=
      (closureStage_invariants hC₀ (n + 1) D hD_stage).2.2 _ k₁.range_mem_distinguished
    have he₁_dc : IsDeltaClosed δ (Set.range e₁) := hdcP _ e₁.range_mem_distinguished
    let E := canonicalAmalgamMarked e₁ k₁ he₁_dc hk₁_dc
    let K := max (n + 1) m
    have hE_stage : E ∈ closureStage δ C₀ (K + 1) := Or.inr
      ⟨B₁, closureStage_mono δ C₀ ((Nat.le_succ n).trans (le_max_left _ _)) hB₁,
       P₁, closureStage_mono δ C₀ (le_max_right _ _) hP₁,
       D, closureStage_mono δ C₀ (le_max_left _ _) hD_stage,
       e₁, k₁, he₁_dc, hk₁_dc, Or.inl rfl⟩
    obtain ⟨z, hz⟩ := canonicalAmalgamMarked_has_singleton_distinguished e₁ k₁
      hC₀.nonneg he₁_dc hk₁_dc ⟨x₁, hx₁⟩
    let embD := canonicalAmalgamMarkedInr e₁ k₁ he₁_dc hk₁_dc
      (univ_mem_canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ huniv₁ huniv₂)
      (closureStage_invariants hC₀ (n + 1) D hD_stage).2.2
    rcases hD with rfl | ⟨S, hS, rfl⟩
    · exact ⟨K + 1, E, hE_stage, z, hz, ⟨embD⟩⟩
    · exact ⟨K + 1, E, hE_stage, z, hz, ⟨embD.comp (D.restrictEmb S hS)⟩⟩

private lemma stage_ap {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) {A B₁ B₂ : MarkedMetricSpace.{u}}
    (hA : A ∈ markedDeltaClosureClass δ C₀)
    (hB₁ : B₁ ∈ markedDeltaClosureClass δ C₀)
    (hB₂ : B₂ ∈ markedDeltaClosureClass δ C₀)
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂) :
    ∃ D ∈ markedDeltaClosureClass δ C₀,
      ∃ (k₁ : MarkedMetricEmb B₁ D) (k₂ : MarkedMetricEmb B₂ D),
        k₁.comp i₁ = k₂.comp i₂ := by
  rcases mem_markedDeltaClosureClass_iff.mp hA with ⟨n₀, A', hA', ⟨φA⟩⟩
  rcases mem_markedDeltaClosureClass_iff.mp hB₁ with ⟨n₁, B₁', hB₁', ⟨φ₁⟩⟩
  rcases mem_markedDeltaClosureClass_iff.mp hB₂ with ⟨n₂, B₂', hB₂', ⟨φ₂⟩⟩
  obtain ⟨_, hunivA', _⟩ := closureStage_invariants hC₀ n₀ A' hA'
  obtain ⟨_, huniv₁', hdc₁'⟩ := closureStage_invariants hC₀ n₁ B₁' hB₁'
  obtain ⟨_, huniv₂', hdc₂'⟩ := closureStage_invariants hC₀ n₂ B₂' hB₂'
  have huniv₁ := (closureClass_invariants hC₀ hB₁).2.1
  have huniv₂ := (closureClass_invariants hC₀ hB₂).2.1
  let j₁ : MarkedMetricEmb A' B₁' := φ₁.compEmb (i₁.comp (φA.symm.toEmb hunivA'))
  let j₂ : MarkedMetricEmb A' B₂' := φ₂.compEmb (i₂.comp (φA.symm.toEmb hunivA'))
  have hj₁_dc : IsDeltaClosed δ (Set.range j₁) := hdc₁' _ j₁.range_mem_distinguished
  have hj₂_dc : IsDeltaClosed δ (Set.range j₂) := hdc₂' _ j₂.range_mem_distinguished
  let N := max n₀ (max n₁ n₂)
  let D := canonicalAmalgamMarked j₁ j₂ hj₁_dc hj₂_dc
  have hD_stage : D ∈ closureStage δ C₀ (N + 1) := Or.inr
    ⟨A', closureStage_mono δ C₀ (le_max_left _ _) hA',
     B₁', closureStage_mono δ C₀ ((le_max_left _ _).trans (le_max_right _ _)) hB₁',
     B₂', closureStage_mono δ C₀ ((le_max_right _ _).trans (le_max_right _ _)) hB₂',
     j₁, j₂, hj₁_dc, hj₂_dc, Or.inl rfl⟩
  let l₁ := canonicalAmalgamMarkedInl j₁ j₂ hj₁_dc hj₂_dc huniv₁' hdc₁'
  let l₂ := canonicalAmalgamMarkedInr j₁ j₂ hj₁_dc hj₂_dc huniv₂' hdc₂'
  refine ⟨D, mem_markedDeltaClosureClass_iff.mpr ⟨N + 1, D, hD_stage, ⟨.refl D⟩⟩,
    l₁.comp (φ₁.toEmb huniv₁), l₂.comp (φ₂.toEmb huniv₂), ?_⟩
  ext a
  have hcomm := DFunLike.congr_fun
    (canonicalAmalgamMarked_inl_comp_eq_inr_comp j₁ j₂ hj₁_dc hj₂_dc huniv₁' hdc₁' huniv₂' hdc₂')
    (φA a)
  simpa only [MarkedMetricEmb.comp_apply, j₁, j₂, MarkedMetricIso.compEmb_apply,
    MarkedMetricIso.toEmb_apply, MarkedMetricIso.symm_apply_apply] using hcomm

/-- Functoriality of `canonicalAmalgamMarked`: commuting marked isomorphisms `φA : A ≃ A'`,
`φ₁ : B₁ ≃ B₁'`, and `φ₂ : B₂ ≃ B₂'` induce a marked isomorphism
`canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ ≃ canonicalAmalgamMarked j₁ j₂ hj₁ hj₂`. -/
@[expose] noncomputable def canonicalAmalgamMarkedCongr
    {A A' B₁ B₁' B₂ B₂' : MarkedMetricSpace.{u}}
    {i₁ : MarkedMetricEmb A B₁} {i₂ : MarkedMetricEmb A B₂}
    {j₁ : MarkedMetricEmb A' B₁'} {j₂ : MarkedMetricEmb A' B₂'}
    {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hj₁ : IsDeltaClosed δ (Set.range j₁))
    (hj₂ : IsDeltaClosed δ (Set.range j₂))
    (φA : MarkedMetricIso A A')
    (φ₁ : MarkedMetricIso B₁ B₁') (φ₂ : MarkedMetricIso B₂ B₂')
    (hc₁ : ∀ a : A, φ₁ (i₁ a) = j₁ (φA a))
    (hc₂ : ∀ a : A, φ₂ (i₂ a) = j₂ (φA a)) :
    MarkedMetricIso (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂)
      (canonicalAmalgamMarked j₁ j₂ hj₁ hj₂) := by
  let inl₁ : B₁ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ := CanonicalAmalgam.inl
  let inr₁ : B₂ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ :=
    CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
  let inl₂ : B₁' → canonicalAmalgamMarked j₁ j₂ hj₁ hj₂ := CanonicalAmalgam.inl
  let inr₂ : B₂' → canonicalAmalgamMarked j₁ j₂ hj₁ hj₂ :=
    CanonicalAmalgam.inr hj₁.isGated hj₂.isGated (canonicalAmalgamBridge j₁ j₂)
  let fFun : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ → canonicalAmalgamMarked j₁ j₂ hj₁ hj₂
    | .inl x => inl₂ (φ₁ x)
    | .inrRest y => inr₂ (φ₂ y.1)
  let gFun : canonicalAmalgamMarked j₁ j₂ hj₁ hj₂ → canonicalAmalgamMarked i₁ i₂ hA₁ hA₂
    | .inl x' => inl₁ (φ₁.symm x')
    | .inrRest y' => inr₁ (φ₂.symm y'.1)
  let e : canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ ≃ᵢ canonicalAmalgamMarked j₁ j₂ hj₁ hj₂ :=
    { toFun := fFun
      invFun := gFun
      left_inv := by
        rintro (x | y)
        · exact congrArg inl₁ (φ₁.symm_apply_apply x)
        · have hy2 : y.1 ∉ Set.range i₂ := y.2
          have hy2' : φ₂ y.1 ∉ Set.range j₂ := by
            rintro ⟨a', ha'⟩; apply hy2; refine ⟨φA.symm a', ?_⟩
            apply φ₂.injective; rw [hc₂, φA.apply_symm_apply, ha']
          change gFun (inr₂ (φ₂ y.1)) = CanonicalAmalgam.inrRest y
          rw [show inr₂ (φ₂ y.1) = CanonicalAmalgam.inrRest ⟨φ₂ y.1, hy2'⟩ from
            CanonicalAmalgam.inr_of_notMem hj₁.isGated hj₂.isGated _ hy2']
          change inr₁ (φ₂.symm (φ₂ y.1)) = _
          rw [φ₂.symm_apply_apply]
          exact CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ hy2
      right_inv := by
        rintro (x' | y')
        · exact congrArg inl₂ (φ₁.apply_symm_apply x')
        · have hy2' : y'.1 ∉ Set.range j₂ := y'.2
          have hy2 : φ₂.symm y'.1 ∉ Set.range i₂ := by
            rintro ⟨a, ha⟩; apply hy2'; refine ⟨φA a, ?_⟩
            rw [← hc₂, ha, φ₂.apply_symm_apply]
          change fFun (inr₁ (φ₂.symm y'.1)) = CanonicalAmalgam.inrRest y'
          rw [show inr₁ (φ₂.symm y'.1) = CanonicalAmalgam.inrRest ⟨φ₂.symm y'.1, hy2⟩ from
            CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ hy2]
          change inr₂ (φ₂ (φ₂.symm y'.1)) = _
          rw [φ₂.apply_symm_apply]
          exact CanonicalAmalgam.inr_of_notMem hj₁.isGated hj₂.isGated _ hy2'
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
        have hgate₁ : ∀ x : B₁,
            Metric.gate (Set.range j₁) hj₁.isGated (φ₁ x) =
              φ₁ (Metric.gate (Set.range i₁) hA₁.isGated x) := fun x ↦ by
          refine Metric.gate_eq_of_isGate hj₁.isGated ⟨?_, ?_⟩
          · obtain ⟨a, ha⟩ := Metric.gate_mem (Set.range i₁) hA₁.isGated x
            exact ⟨φA a, by rw [← hc₁, ha]⟩
          · rintro _ ⟨a', rfl⟩
            have ha := Metric.dist_eq_dist_gate_add (Set.range i₁) hA₁.isGated x
              ⟨φA.symm a', rfl⟩
            simpa only [← φ₁.dist_eq, hc₁, φA.apply_symm_apply] using ha
        have hgate₂ : ∀ y : B₂,
            Metric.gate (Set.range j₂) hj₂.isGated (φ₂ y) =
              φ₂ (Metric.gate (Set.range i₂) hA₂.isGated y) := fun y ↦ by
          refine Metric.gate_eq_of_isGate hj₂.isGated ⟨?_, ?_⟩
          · obtain ⟨a, ha⟩ := Metric.gate_mem (Set.range i₂) hA₂.isGated y
            exact ⟨φA a, by rw [← hc₂, ha]⟩
          · rintro _ ⟨a', rfl⟩
            have ha := Metric.dist_eq_dist_gate_add (Set.range i₂) hA₂.isGated y
              ⟨φA.symm a', rfl⟩
            simpa only [← φ₂.dist_eq, hc₂, φA.apply_symm_apply] using ha
        have hcross : ∀ (x : B₁) (y : B₂),
            CanonicalAmalgam.crossDist hj₁.isGated hj₂.isGated
              (canonicalAmalgamBridge j₁ j₂) (φ₁ x) (φ₂ y) =
            CanonicalAmalgam.crossDist hA₁.isGated hA₂.isGated
              (canonicalAmalgamBridge i₁ i₂) x y := fun x y ↦ by
          rw [CanonicalAmalgam.crossDist_def, CanonicalAmalgam.crossDist_def]
          obtain ⟨a, ha⟩ := Metric.gate_mem (Set.range i₁) hA₁.isGated x
          have hsub : (⟨Metric.gate (Set.range i₁) hA₁.isGated x,
                Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩ : Set.range i₁) =
              ⟨i₁ a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
          have hsub' : (⟨Metric.gate (Set.range j₁) hj₁.isGated (φ₁ x),
                Metric.gate_mem (Set.range j₁) hj₁.isGated (φ₁ x)⟩ : Set.range j₁) =
              ⟨j₁ (φA a), ⟨φA a, rfl⟩⟩ := by
            apply Subtype.ext
            dsimp only
            rw [hgate₁ x, ← hc₁, ha]
          have h1 : (canonicalAmalgamBridge i₁ i₂
              ⟨Metric.gate (Set.range i₁) hA₁.isGated x,
                Metric.gate_mem (Set.range i₁) hA₁.isGated x⟩).1 = i₂ a := by
            rw [hsub, canonicalAmalgamBridge_apply_mem]
          have h2 : (canonicalAmalgamBridge j₁ j₂
              ⟨Metric.gate (Set.range j₁) hj₁.isGated (φ₁ x),
                Metric.gate_mem (Set.range j₁) hj₁.isGated (φ₁ x)⟩).1 = j₂ (φA a) := by
            rw [hsub', canonicalAmalgamBridge_apply_mem]
          rw [h1, h2, hgate₁ x, hgate₂ y, ← hc₂, φ₁.dist_eq, φ₂.dist_eq, φ₂.dist_eq]
        cases p with
        | inl x₁ =>
          cases q with
          | inl x₂ => exact φ₁.dist_eq x₁ x₂
          | inrRest y₂ =>
            have hq : CanonicalAmalgam.inrRest y₂ = inr₁ y₂.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₂.2).symm
            change dist (inl₂ (φ₁ x₁)) (inr₂ (φ₂ y₂.1)) =
              dist (inl₁ x₁) (CanonicalAmalgam.inrRest y₂)
            rw [hq]
            exact (CanonicalAmalgam.dist_inl_inr hj₁.isGated hj₂.isGated _
              (φ₁ x₁) (φ₂ y₂.1)).trans ((hcross x₁ y₂.1).trans
              (CanonicalAmalgam.dist_inl_inr hA₁.isGated hA₂.isGated _ x₁ y₂.1).symm)
        | inrRest y₁ =>
          cases q with
          | inl x₂ =>
            have hp : CanonicalAmalgam.inrRest y₁ = inr₁ y₁.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₁.2).symm
            change dist (inr₂ (φ₂ y₁.1)) (inl₂ (φ₁ x₂)) =
              dist (CanonicalAmalgam.inrRest y₁) (inl₁ x₂)
            rw [hp]
            exact (CanonicalAmalgam.dist_inr_inl hj₁.isGated hj₂.isGated _
              (φ₂ y₁.1) (φ₁ x₂)).trans ((hcross x₂ y₁.1).trans
              (CanonicalAmalgam.dist_inr_inl hA₁.isGated hA₂.isGated _ y₁.1 x₂).symm)
          | inrRest y₂ =>
            have hp : CanonicalAmalgam.inrRest y₁ = inr₁ y₁.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₁.2).symm
            have hq : CanonicalAmalgam.inrRest y₂ = inr₁ y₂.1 :=
              (CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ y₂.2).symm
            change dist (inr₂ (φ₂ y₁.1)) (inr₂ (φ₂ y₂.1)) =
              dist (CanonicalAmalgam.inrRest y₁) (CanonicalAmalgam.inrRest y₂)
            rw [hp, hq]
            exact (CanonicalAmalgam.dist_inr_inr hj₁.isGated hj₂.isGated _
              (φ₂ y₁.1) (φ₂ y₂.1)).trans ((φ₂.dist_eq y₁.1 y₂.1).trans
              (CanonicalAmalgam.dist_inr_inr hA₁.isGated hA₂.isGated _ y₁.1 y₂.1).symm) }
  have he_inl : ∀ x : B₁, e (inl₁ x) = inl₂ (φ₁ x) := fun _ ↦ rfl
  have he_inr : ∀ y : B₂, e (inr₁ y) = inr₂ (φ₂ y) := fun y ↦ by
    by_cases hy : y ∈ Set.range i₂
    · rcases hy with ⟨a, rfl⟩
      have hcomm1 : inl₁ (i₁ a) = inr₁ (i₂ a) := by
        have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated
          (canonicalAmalgamBridge i₁ i₂) ⟨i₁ a, ⟨a, rfl⟩⟩
        rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h
      have hcomm2 : inl₂ (j₁ (φA a)) = inr₂ (j₂ (φA a)) := by
        have h := CanonicalAmalgam.inl_eq_inr hj₁.isGated hj₂.isGated
          (canonicalAmalgamBridge j₁ j₂) ⟨j₁ (φA a), ⟨φA a, rfl⟩⟩
        rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem j₁ j₂ (φA a))] at h
      rw [← hcomm1, he_inl, hc₁, hcomm2, ← hc₂]
    · have hyEq : inr₁ y = CanonicalAmalgam.inrRest ⟨y, hy⟩ :=
        CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ hy
      rw [hyEq]
      rfl
  refine ⟨e, fun S ↦ ?_⟩
  have hrange₁ : e '' Set.range inl₁ = Set.range inl₂ := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨φ₁ x, (he_inl x).symm⟩
    · rintro ⟨x', rfl⟩; exact ⟨inl₁ (φ₁.symm x'), ⟨φ₁.symm x', rfl⟩,
        by rw [he_inl, φ₁.apply_symm_apply]⟩
  have hrange₂ : e '' Set.range inr₁ = Set.range inr₂ := by
    ext z; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨φ₂ y, (he_inr y).symm⟩
    · rintro ⟨y', rfl⟩; exact ⟨inr₁ (φ₂.symm y'), ⟨φ₂.symm y', rfl⟩,
        by rw [he_inr, φ₂.apply_symm_apply]⟩
  have hpre₁ : inl₂ ⁻¹' (e '' S) = φ₁ '' (inl₁ ⁻¹' S) := by
    ext x'; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · intro h
      have hx : e (inl₁ (φ₁.symm x')) ∈ e '' S := by rwa [he_inl, φ₁.apply_symm_apply]
      exact ⟨φ₁.symm x', e.injective.mem_set_image.mp hx, φ₁.apply_symm_apply x'⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨inl₁ x, hx, he_inl x⟩
  have hpre₂ : inr₂ ⁻¹' (e '' S) = φ₂ '' (inr₁ ⁻¹' S) := by
    ext y'; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · intro h
      have hy : e (inr₁ (φ₂.symm y')) ∈ e '' S := by rwa [he_inr, φ₂.apply_symm_apply]
      exact ⟨φ₂.symm y', e.injective.mem_set_image.mp hy, φ₂.apply_symm_apply y'⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨inr₁ y, hy, he_inr y⟩
  have hne₁ : ((e '' S) ∩ Set.range inl₂).Nonempty ↔ (S ∩ Set.range inl₁).Nonempty := by
    rw [← hrange₁, ← Set.image_inter e.injective, Set.image_nonempty]
  have hne₂ : ((e '' S) ∩ Set.range inr₂).Nonempty ↔ (S ∩ Set.range inr₁).Nonempty := by
    rw [← hrange₂, ← Set.image_inter e.injective, Set.image_nonempty]
  change (IsDeltaClosed δ (e '' S) ∧
      ((e '' S ∩ Set.range inl₂).Nonempty → inl₂ ⁻¹' (e '' S) ∈ B₁'.distinguished) ∧
      ((e '' S ∩ Set.range inr₂).Nonempty → inr₂ ⁻¹' (e '' S) ∈ B₂'.distinguished)) ↔
    (IsDeltaClosed δ S ∧
      ((S ∩ Set.range inl₁).Nonempty → inl₁ ⁻¹' S ∈ B₁.distinguished) ∧
      ((S ∩ Set.range inr₁).Nonempty → inr₁ ⁻¹' S ∈ B₂.distinguished))
  rw [isDeltaClosed_image_isometryEquiv_iff e, hne₁, hne₂, hpre₁, hpre₂,
    φ₁.image_mem_distinguished_iff, φ₂.image_mem_distinguished_iff]

@[simp]
lemma canonicalAmalgamMarkedCongr_inl
    {A A' B₁ B₁' B₂ B₂' : MarkedMetricSpace.{u}}
    {i₁ : MarkedMetricEmb A B₁} {i₂ : MarkedMetricEmb A B₂}
    {j₁ : MarkedMetricEmb A' B₁'} {j₂ : MarkedMetricEmb A' B₂'}
    {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hj₁ : IsDeltaClosed δ (Set.range j₁))
    (hj₂ : IsDeltaClosed δ (Set.range j₂))
    (φA : MarkedMetricIso A A')
    (φ₁ : MarkedMetricIso B₁ B₁') (φ₂ : MarkedMetricIso B₂ B₂')
    (hc₁ : ∀ a : A, φ₁ (i₁ a) = j₁ (φA a))
    (hc₂ : ∀ a : A, φ₂ (i₂ a) = j₂ (φA a)) (x : B₁) :
    canonicalAmalgamMarkedCongr hA₁ hA₂ hj₁ hj₂ φA φ₁ φ₂ hc₁ hc₂
      (CanonicalAmalgam.inl x : CanonicalAmalgam hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂)) =
      (CanonicalAmalgam.inl (φ₁ x) : CanonicalAmalgam hj₁.isGated hj₂.isGated
        (canonicalAmalgamBridge j₁ j₂)) := rfl

@[simp]
lemma canonicalAmalgamMarkedCongr_inr
    {A A' B₁ B₁' B₂ B₂' : MarkedMetricSpace.{u}}
    {i₁ : MarkedMetricEmb A B₁} {i₂ : MarkedMetricEmb A B₂}
    {j₁ : MarkedMetricEmb A' B₁'} {j₂ : MarkedMetricEmb A' B₂'}
    {δ : ℝ}
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂))
    (hj₁ : IsDeltaClosed δ (Set.range j₁))
    (hj₂ : IsDeltaClosed δ (Set.range j₂))
    (φA : MarkedMetricIso A A')
    (φ₁ : MarkedMetricIso B₁ B₁') (φ₂ : MarkedMetricIso B₂ B₂')
    (hc₁ : ∀ a : A, φ₁ (i₁ a) = j₁ (φA a))
    (hc₂ : ∀ a : A, φ₂ (i₂ a) = j₂ (φA a)) (y : B₂) :
    canonicalAmalgamMarkedCongr hA₁ hA₂ hj₁ hj₂ φA φ₁ φ₂ hc₁ hc₂
      (CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂) y) =
      CanonicalAmalgam.inr hj₁.isGated hj₂.isGated (canonicalAmalgamBridge j₁ j₂)
        (φ₂ y) := by
  by_cases hy : y ∈ Set.range i₂
  · rcases hy with ⟨a, rfl⟩
    have hcomm1 : (CanonicalAmalgam.inl (i₁ a) :
        CanonicalAmalgam hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)) =
        CanonicalAmalgam.inr hA₁.isGated hA₂.isGated (canonicalAmalgamBridge i₁ i₂)
          (i₂ a) := by
      have h := CanonicalAmalgam.inl_eq_inr hA₁.isGated hA₂.isGated
        (canonicalAmalgamBridge i₁ i₂) ⟨i₁ a, ⟨a, rfl⟩⟩
      rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem i₁ i₂ a)] at h
    have hcomm2 : (CanonicalAmalgam.inl (j₁ (φA a)) :
        CanonicalAmalgam hj₁.isGated hj₂.isGated (canonicalAmalgamBridge j₁ j₂)) =
        CanonicalAmalgam.inr hj₁.isGated hj₂.isGated (canonicalAmalgamBridge j₁ j₂)
          (j₂ (φA a)) := by
      have h := CanonicalAmalgam.inl_eq_inr hj₁.isGated hj₂.isGated
        (canonicalAmalgamBridge j₁ j₂) ⟨j₁ (φA a), ⟨φA a, rfl⟩⟩
      rwa [congrArg Subtype.val (canonicalAmalgamBridge_apply_mem j₁ j₂ (φA a))] at h
    rw [← hcomm1, canonicalAmalgamMarkedCongr_inl, hc₁, hcomm2, ← hc₂]
  · rw [CanonicalAmalgam.inr_of_notMem hA₁.isGated hA₂.isGated _ hy]
    rfl

/-- Membership of `canonicalAmalgamMarked` in `markedDeltaClosureClass` whenever `A, B₁, B₂` belong
to `markedDeltaClosureClass`. -/
theorem canonicalAmalgamMarked_mem_markedDeltaClosureClass
    {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀)
    {A B₁ B₂ : MarkedMetricSpace.{u}}
    (hA : A ∈ markedDeltaClosureClass δ C₀)
    (hB₁ : B₁ ∈ markedDeltaClosureClass δ C₀)
    (hB₂ : B₂ ∈ markedDeltaClosureClass δ C₀)
    (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
    (hA₁ : IsDeltaClosed δ (Set.range i₁))
    (hA₂ : IsDeltaClosed δ (Set.range i₂)) :
    canonicalAmalgamMarked i₁ i₂ hA₁ hA₂ ∈ markedDeltaClosureClass δ C₀ := by
  rcases mem_markedDeltaClosureClass_iff.mp hA with ⟨n₀, A', hA', ⟨φA⟩⟩
  rcases mem_markedDeltaClosureClass_iff.mp hB₁ with ⟨n₁, B₁', hB₁', ⟨φ₁⟩⟩
  rcases mem_markedDeltaClosureClass_iff.mp hB₂ with ⟨n₂, B₂', hB₂', ⟨φ₂⟩⟩
  obtain ⟨_, hunivA', _⟩ := closureStage_invariants hC₀ n₀ A' hA'
  obtain ⟨_, _, hdc₁'⟩ := closureStage_invariants hC₀ n₁ B₁' hB₁'
  obtain ⟨_, _, hdc₂'⟩ := closureStage_invariants hC₀ n₂ B₂' hB₂'
  let j₁ : MarkedMetricEmb A' B₁' := φ₁.compEmb (i₁.comp (φA.symm.toEmb hunivA'))
  let j₂ : MarkedMetricEmb A' B₂' := φ₂.compEmb (i₂.comp (φA.symm.toEmb hunivA'))
  have hj₁_dc : IsDeltaClosed δ (Set.range j₁) := hdc₁' _ j₁.range_mem_distinguished
  have hj₂_dc : IsDeltaClosed δ (Set.range j₂) := hdc₂' _ j₂.range_mem_distinguished
  let N := max n₀ (max n₁ n₂)
  let D := canonicalAmalgamMarked j₁ j₂ hj₁_dc hj₂_dc
  have hD_stage : D ∈ closureStage δ C₀ (N + 1) := Or.inr
    ⟨A', closureStage_mono δ C₀ (le_max_left _ _) hA',
     B₁', closureStage_mono δ C₀ ((le_max_left _ _).trans (le_max_right _ _)) hB₁',
     B₂', closureStage_mono δ C₀ ((le_max_right _ _).trans (le_max_right _ _)) hB₂',
     j₁, j₂, hj₁_dc, hj₂_dc, Or.inl rfl⟩
  have hc₁ : ∀ a : A, φ₁ (i₁ a) = j₁ (φA a) := fun a ↦ by
    simp only [j₁, MarkedMetricIso.compEmb_apply, MarkedMetricEmb.comp_apply,
      MarkedMetricIso.toEmb_apply, MarkedMetricIso.symm_apply_apply]
  have hc₂ : ∀ a : A, φ₂ (i₂ a) = j₂ (φA a) := fun a ↦ by
    simp only [j₂, MarkedMetricIso.compEmb_apply, MarkedMetricEmb.comp_apply,
      MarkedMetricIso.toEmb_apply, MarkedMetricIso.symm_apply_apply]
  exact mem_markedDeltaClosureClass_iff.mpr ⟨N + 1, D, hD_stage,
    ⟨canonicalAmalgamMarkedCongr hA₁ hA₂ hj₁_dc hj₂_dc φA φ₁ φ₂ hc₁ hc₂⟩⟩

private noncomputable def singletonConstEmb {P₁ P₂ : MarkedMetricSpace.{u}} {δ : ℝ}
    (hdc₁ : ∀ S ∈ P₁.distinguished, IsDeltaClosed δ S)
    (hdc₂ : ∀ T ∈ P₂.distinguished, IsDeltaClosed δ T)
    {x₁ : P₁} (hx₁ : ({x₁} : Set P₁) ∈ P₁.distinguished)
    {x₂ : P₂} (hx₂ : ({x₂} : Set P₂) ∈ P₂.distinguished) :
    MarkedMetricEmb (P₁.restrict {x₁} hx₁) P₂ where
  toFun _ := x₂
  isometry' := Isometry.of_dist_eq fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
    cases Set.mem_singleton_iff.mp h1; cases Set.mem_singleton_iff.mp h2
    exact (dist_self _).trans (dist_self _).symm
  range_mem := by
    have hR : Set.range (fun _ : P₁.restrict {x₁} hx₁ ↦ x₂) = {x₂} := by
      ext y; exact ⟨by rintro ⟨_, rfl⟩; rfl, fun hy ↦ ⟨⟨x₁, rfl⟩, hy.symm⟩⟩
    rwa [hR]
  image_mem_iff U := by
    by_cases hU : (⟨x₁, rfl⟩ : P₁.restrict {x₁} hx₁) ∈ U
    · have hU' : U = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨y, hy⟩ ↦ by
        cases Set.mem_singleton_iff.mp hy; exact hU
      subst hU'
      have h1 : (fun _ : P₁.restrict {x₁} hx₁ ↦ x₂) '' Set.univ = {x₂} := by
        ext y; exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨⟨x₁, rfl⟩, trivial, hy.symm⟩⟩
      rw [h1]
      exact ⟨fun _ ↦ P₁.univ_mem_restrict {x₁} hx₁, fun _ ↦ hx₂⟩
    · have hU' : U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨y, hy⟩ h ↦ by
        cases Set.mem_singleton_iff.mp hy; exact hU h
      subst hU'
      change (fun _ : P₁.restrict {x₁} hx₁ ↦ x₂) '' ∅ ∈ P₂.distinguished ↔
        ((↑) : ({x₁} : Set P₁) → P₁) '' ∅ ∈ P₁.distinguished
      rw [Set.image_empty, Set.image_empty]
      exact ⟨fun h ↦ False.elim ((hdc₂ ∅ h).nonempty.ne_empty rfl),
        fun h ↦ False.elim ((hdc₁ ∅ h).nonempty.ne_empty rfl)⟩

/-- **Theorem 3.13, Fraïssé property**: for any marked
$\delta$-hyperbolic class `C₀`, its closure `markedDeltaClosureClass δ C₀` is a marked Fraïssé
class. -/
theorem isMarkedFraisse_markedDeltaClosureClass {δ : ℝ}
    {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀) :
    IsMarkedFraisse (markedDeltaClosureClass δ C₀) where
  nonempty := let ⟨M, hM⟩ := hC₀.nonempty; ⟨M, subset_markedDeltaClosureClass hC₀ hM⟩
  univ_mem _ hM := (closureClass_invariants hC₀ hM).2.1
  essentiallyCountable :=
    ⟨⋃ n, closureStage δ C₀ n,
      by
        rintro N hN; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hN
        exact mem_markedDeltaClosureClass_iff.mpr ⟨n, N, hn, ⟨.refl N⟩⟩,
      Set.countable_iUnion (closureStage_countable hC₀),
      fun M hM ↦ by
        rcases mem_markedDeltaClosureClass_iff.mp hM with ⟨n, N, hN, hφ⟩
        exact ⟨N, Set.mem_iUnion.mpr ⟨n, hN⟩, hφ⟩⟩
  countable_emb_quot A hA B hB := by
    have hUnivA := (closureClass_invariants hC₀ hA).2.1
    rcases mem_markedDeltaClosureClass_iff.mp hA with ⟨n, A', hA', ⟨φA⟩⟩
    rcases mem_markedDeltaClosureClass_iff.mp hB with ⟨m, B', hB', ⟨φB⟩⟩
    have _ := countable_emb_congr hUnivA φA φB (closureStage_countable_emb hC₀ n m A' hA' B' hB')
    exact Quotient.countable
  hp M hM T hT := by
    rcases mem_markedDeltaClosureClass_iff.mp hM with ⟨n, N, hN, ⟨φ⟩⟩
    have hT' : φ '' T ∈ N.distinguished := (φ.image_mem_distinguished_iff T).mpr hT
    obtain ⟨N', hN', ⟨ψ⟩⟩ := closureStage_restrict hN (φ '' T) hT'
    have hMem : ∀ x : T, φ x.1 ∈ φ '' T := fun x ↦ ⟨x.1, x.2, rfl⟩
    let isoT : MarkedMetricIso (M.restrict T hT) (N.restrict (φ '' T) hT') :=
      { toIsometryEquiv :=
          { toFun := fun x ↦ ⟨φ x.1, hMem x⟩
            invFun := fun y ↦ ⟨φ.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
            left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
            isometry_toFun := Isometry.of_dist_eq fun x y ↦ φ.dist_eq x.1 y.1 }
        map_distinguished_iff U := by
          let g : T → φ '' T := fun x ↦ ⟨φ x.1, hMem x⟩
          change ((↑) : φ '' T → N) '' (g '' U) ∈ N.distinguished ↔
            ((↑) : T → M) '' U ∈ M.distinguished
          have hEq : ((↑) : φ '' T → N) '' (g '' U) = φ '' (((↑) : T → M) '' U) := by
            ext z; simp only [Set.mem_image]
            exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩,
              by rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩; exact ⟨g x, ⟨x, hxU, rfl⟩, rfl⟩⟩
          rw [hEq, φ.image_mem_distinguished_iff] }
    exact ⟨N', mem_markedDeltaClosureClass_iff.mpr ⟨n, N', hN', ⟨.refl N'⟩⟩, ⟨isoT.trans ψ⟩⟩
  jep A hA B hB := by
    rcases mem_markedDeltaClosureClass_iff.mp hA with ⟨nA, A', hA', ⟨φA⟩⟩
    rcases mem_markedDeltaClosureClass_iff.mp hB with ⟨nB, B', hB', ⟨φB⟩⟩
    obtain ⟨m₁, P₁, hP₁, x₁, hx₁, ⟨e₁⟩⟩ := closureStage_exists_singleton_ext hC₀ hA'
    obtain ⟨m₂, P₂, hP₂, x₂, hx₂, ⟨e₂⟩⟩ := closureStage_exists_singleton_ext hC₀ hB'
    let S₁ := P₁.restrict {x₁} hx₁
    obtain ⟨S₁', hS₁', ⟨ψ₁⟩⟩ := closureStage_restrict hP₁ {x₁} hx₁
    have hS₁_mem : S₁ ∈ markedDeltaClosureClass δ C₀ :=
      mem_markedDeltaClosureClass_iff.mpr ⟨m₁, S₁', hS₁', ⟨ψ₁⟩⟩
    have hP₁_mem : P₁ ∈ markedDeltaClosureClass δ C₀ :=
      mem_markedDeltaClosureClass_iff.mpr ⟨m₁, P₁, hP₁, ⟨.refl P₁⟩⟩
    have hP₂_mem : P₂ ∈ markedDeltaClosureClass δ C₀ :=
      mem_markedDeltaClosureClass_iff.mpr ⟨m₂, P₂, hP₂, ⟨.refl P₂⟩⟩
    let j₁ := P₁.restrictEmb {x₁} hx₁
    let j₂ := singletonConstEmb
      (closureStage_invariants hC₀ m₁ P₁ hP₁).2.2
      (closureStage_invariants hC₀ m₂ P₂ hP₂).2.2 hx₁ hx₂
    obtain ⟨D, hD, k₁, k₂, -⟩ := stage_ap hC₀ hS₁_mem hP₁_mem hP₂_mem j₁ j₂
    have hUnivA := (closureClass_invariants hC₀ hA).2.1
    have hUnivB := (closureClass_invariants hC₀ hB).2.1
    exact ⟨D, hD, ⟨k₁.comp (e₁.comp (φA.toEmb hUnivA))⟩, ⟨k₂.comp (e₂.comp (φB.toEmb hUnivB))⟩⟩
  ap _ hA _ hB₁ _ hB₂ i₁ i₂ := stage_ap hC₀ hA hB₁ hB₂ i₁ i₂

/-- **Amalgamation-to-limit permanence**: *every* marked Fraïssé limit `M` of a class `C` whose
members are $\delta$-hyperbolic with all distinguished subsets $\delta$-closed is itself
$\delta$-hyperbolic and has every distinguished subset $\delta$-closed in `M`. -/
theorem isMarkedFraisseLimit_deltaHyperbolic_of_amalgam_closed {δ : ℝ} (hδ : 0 ≤ δ)
    {C : Set MarkedMetricSpace.{u}}
    (hC_hyp : ∀ A ∈ C, Metric.IsDeltaHyperbolic A δ)
    (hC_dc : ∀ A ∈ C, ∀ S ∈ A.distinguished, IsDeltaClosed δ S)
    {M : MarkedMetricSpace.{u}} (hM : IsMarkedFraisseLimit C M) :
    Metric.IsDeltaHyperbolic M δ ∧ ∀ S ∈ M.distinguished, IsDeltaClosed δ S := by
  obtain ⟨chain, hchain_mem, hchain_mono, hchain_univ, hchain_cof⟩ := hM.cofinal
  have hhyp : Metric.IsDeltaHyperbolic M δ := by
    rw [Metric.isDeltaHyperbolic_iff_four_point]
    refine ⟨hδ, fun x₁ x₂ x₃ x₄ ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ x₁)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ x₂)
    obtain ⟨n₃, hn₃⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ x₃)
    obtain ⟨n₄, hn₄⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ x₄)
    let N := max (max n₁ n₂) (max n₃ n₄)
    obtain ⟨A, hA, ⟨φ⟩⟩ := hM.age (chain N) (hchain_mem N)
    have hhypA : Metric.IsDeltaHyperbolic (M.restrict (chain N) (hchain_mem N)) δ :=
      φ.isometry.isDeltaHyperbolic (hC_hyp A hA)
    exact hhypA.four_point
      ⟨x₁, hchain_mono ((le_max_left n₁ n₂).trans (le_max_left _ _)) hn₁⟩
      ⟨x₂, hchain_mono ((le_max_right n₁ n₂).trans (le_max_left _ _)) hn₂⟩
      ⟨x₃, hchain_mono ((le_max_left n₃ n₄).trans (le_max_right _ _)) hn₃⟩
      ⟨x₄, hchain_mono ((le_max_right n₃ n₄).trans (le_max_right _ _)) hn₄⟩
  have hdc : ∀ S ∈ M.distinguished, IsDeltaClosed δ S := fun S hS ↦ by
    obtain ⟨n₀, hn₀⟩ := hchain_cof S hS
    have hsub_dc : ∀ n, S ⊆ chain n →
        IsDeltaClosed δ (((↑) : chain n → M) ⁻¹' S) := fun n hSn ↦ by
      obtain ⟨A, hA, ⟨φ⟩⟩ := hM.age (chain n) (hchain_mem n)
      have himg := (φ.image_mem_distinguished_iff _).mpr
        (M.preimage_mem_restrict_distinguished (hchain_mem n) hS hSn)
      exact (isDeltaClosed_image_isometryEquiv_iff φ.toIsometryEquiv).mp
        (hC_dc A hA _ himg)
    have hS_ne : S.Nonempty := by
      obtain ⟨A, hA, ⟨φ⟩⟩ := hM.age S hS
      obtain ⟨x, _⟩ := (hC_dc A hA _ ((φ.image_mem_distinguished_iff Set.univ).mpr
        (M.univ_mem_restrict S hS))).nonempty
      exact ⟨(φ.symm x).1, (φ.symm x).2⟩
    have hgate : ∀ b : M, ∃ g : M, Metric.IsGate S b g := fun b ↦ by
      obtain ⟨nb, hnb⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ b)
      have hSn := hn₀.trans (hchain_mono (le_max_left n₀ nb))
      exact ((isDeltaClosed_subtype_iff hSn).mp
        (hsub_dc (max n₀ nb) hSn)).1.2 b (hchain_mono (le_max_right n₀ nb) hnb)
    refine isDeltaClosed_iff.mpr ⟨⟨hS_ne, hgate⟩,
      fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ b₁)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp (hchain_univ.symm ▸ Set.mem_univ b₂)
    have hSn := hn₀.trans (hchain_mono (le_max_left n₀ (max n₁ n₂)))
    exact ((isDeltaClosed_subtype_iff hSn).mp (hsub_dc (max n₀ (max n₁ n₂)) hSn)).2
      (hchain_mono ((le_max_left n₁ n₂).trans (le_max_right _ _)) hn₁)
      (hchain_mono ((le_max_right n₁ n₂).trans (le_max_right _ _)) hn₂) hb₁ hb₂ hg₁ hg₂ hgt
  exact ⟨hhyp, hdc⟩

/-- Canonical marked Fraïssé limit $\mathbb{H}_{\mathcal{C}_0}$ of a marked $\delta$-hyperbolic
class `C₀`. -/
@[expose] noncomputable def markedHyperbolicLimit {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) : MarkedMetricSpace.{u} :=
  (isMarkedFraisse_markedDeltaClosureClass hC₀).exists_limit.choose

/-- **Theorem 3.13**: for every marked $\delta$-hyperbolic class
`C₀`, `markedHyperbolicLimit hC₀` is a marked Fraïssé limit of `markedDeltaClosureClass δ C₀`, is
Gromov $\delta$-hyperbolic, has all distinguished subsets $\delta$-closed, embeds every member of
`C₀` as a distinguished $\delta$-closed subspace, extends every marked isomorphism between
distinguished subspaces to an automorphism, and is unique up to marked isomorphism. -/
theorem exists_markedHyperbolicLimit_of_markedDeltaClass {δ : ℝ}
    {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀) :
    let H := markedHyperbolicLimit hC₀
    IsMarkedFraisseLimit (markedDeltaClosureClass δ C₀) H ∧
    Metric.IsDeltaHyperbolic H δ ∧
    (∀ S ∈ H.distinguished, IsDeltaClosed δ S) ∧
    (∀ A ∈ C₀, Nonempty (MarkedMetricEmb A H)) ∧
    (∀ (S T : Set H) (hS : S ∈ H.distinguished) (hT : T ∈ H.distinguished)
      (f : MarkedMetricIso (H.restrict S hS) (H.restrict T hT)),
      ∃ φ : MarkedMetricIso H H, ∀ s : S, φ s.1 = (f s).1) ∧
    (∀ M : MarkedMetricSpace.{u},
      IsMarkedFraisseLimit (markedDeltaClosureClass δ C₀) M →
      Nonempty (MarkedMetricIso M H)) := by
  let H := markedHyperbolicLimit hC₀
  have hH : IsMarkedFraisseLimit (markedDeltaClosureClass δ C₀) H :=
    (isMarkedFraisse_markedDeltaClosureClass hC₀).exists_limit.choose_spec
  have ⟨hhyp, hdc⟩ := isMarkedFraisseLimit_deltaHyperbolic_of_amalgam_closed hC₀.nonneg
    (fun _ hA ↦ (closureClass_invariants hC₀ hA).1)
    (fun _ hA ↦ (closureClass_invariants hC₀ hA).2.2) hH
  exact ⟨hH, hhyp, hdc,
    fun A hA ↦ hH.universal A (subset_markedDeltaClosureClass hC₀ hA),
    hH.homogeneous, fun _ hM ↦ hM.nonempty_iso hH⟩

/-- If every space in `C₀` is finite, then every distinguished subset of
`markedHyperbolicLimit hC₀` is finite. -/
theorem finite_distinguished_markedHyperbolicLimit {δ : ℝ}
    {C₀ : Set MarkedMetricSpace.{u}} (hC₀ : IsMarkedDeltaClass δ C₀)
    (hfin : ∀ M ∈ C₀, Finite M) :
    ∀ S ∈ (markedHyperbolicLimit hC₀).distinguished, S.Finite := by
  have hL := (isMarkedFraisse_markedDeltaClosureClass hC₀).exists_limit.choose_spec
  intro S hS
  obtain ⟨A, hA, ⟨φ⟩⟩ := hL.age S hS
  have _ : Finite A := finite_of_mem_markedDeltaClosureClass hC₀ hfin hA
  exact Set.finite_coe_iff.mp (Finite.of_equiv A φ.toIsometryEquiv.toEquiv.symm)

/-- Every member of `markedDeltaClosureClass δ C₀` is $\delta$-hyperbolic, has `Set.univ`
distinguished, and has all distinguished subsets $\delta$-closed. -/
theorem markedDeltaClosureClass_invariants {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀) {M : MarkedMetricSpace.{u}}
    (hM : M ∈ markedDeltaClosureClass δ C₀) :
    Metric.IsDeltaHyperbolic M δ ∧ Set.univ ∈ M.distinguished ∧
      (∀ S ∈ M.distinguished, IsDeltaClosed δ S) :=
  closureClass_invariants hC₀ hM

/-- Structural induction principle on `markedDeltaClosureClass δ C₀` for any property `P` closed
under marked isomorphism, distinguished restrictions, and `canonicalAmalgamMarked`. -/
theorem markedDeltaClosureClass_induction {δ : ℝ} {C₀ : Set MarkedMetricSpace.{u}}
    (hC₀ : IsMarkedDeltaClass δ C₀)
    {P : MarkedMetricSpace.{u} → Prop}
    (hbase : ∀ M ∈ C₀, P M)
    (hrestrict : ∀ ⦃M : MarkedMetricSpace.{u}⦄,
      (∀ T ∈ M.distinguished, IsDeltaClosed δ T) → P M →
      ∀ (S : Set M) (hS : S ∈ M.distinguished), P (M.restrict S hS))
    (hamalgam : ∀ ⦃A B₁ B₂ : MarkedMetricSpace.{u}⦄,
      Set.univ ∈ B₁.distinguished → (∀ T ∈ B₁.distinguished, IsDeltaClosed δ T) →
      Set.univ ∈ B₂.distinguished → (∀ T ∈ B₂.distinguished, IsDeltaClosed δ T) →
      P A → P B₁ → P B₂ →
      ∀ (i₁ : MarkedMetricEmb A B₁) (i₂ : MarkedMetricEmb A B₂)
        (hA₁ : IsDeltaClosed δ (Set.range i₁)) (hA₂ : IsDeltaClosed δ (Set.range i₂)),
        P (canonicalAmalgamMarked i₁ i₂ hA₁ hA₂))
    (hiso : ∀ ⦃M N : MarkedMetricSpace.{u}⦄, P N → MarkedMetricIso M N → P M)
    {M : MarkedMetricSpace.{u}} (hM : M ∈ markedDeltaClosureClass δ C₀) : P M := by
  have hstage : ∀ n : ℕ, ∀ N ∈ closureStage δ C₀ n, P N := by
    intro n; induction n with
    | zero =>
      rintro N (hN | ⟨M₀, hM₀, S, hS, rfl⟩)
      · exact hbase N ((skeleton_spec hC₀).1 hN)
      · have h₀ := (skeleton_spec hC₀).1 hM₀
        exact hrestrict (hC₀.all_deltaClosed M₀ h₀) (hbase M₀ h₀) S hS
    | succ n ih =>
      rintro N (hN | ⟨A, hA, B₁, hB₁, B₂, hB₂, i₁, i₂, hA₁, hA₂, hD⟩)
      · exact ih N hN
      · obtain ⟨_, huniv₁, hdc₁⟩ := closureStage_invariants hC₀ n B₁ hB₁
        obtain ⟨_, huniv₂, hdc₂⟩ := closureStage_invariants hC₀ n B₂ hB₂
        have hAm :=
          hamalgam huniv₁ hdc₁ huniv₂ hdc₂ (ih A hA) (ih B₁ hB₁) (ih B₂ hB₂) i₁ i₂ hA₁ hA₂
        rcases hD with rfl | ⟨S, hS, rfl⟩
        · exact hAm
        · exact hrestrict (canonicalAmalgamMarked_all_deltaClosed i₁ i₂ hA₁ hA₂) hAm S hS
  rcases mem_markedDeltaClosureClass_iff.mp hM with ⟨n, N, hN, ⟨φ⟩⟩
  exact hiso (hstage n N hN) φ

end MarkedDeltaClass

end Papers.arxiv_2502_14813

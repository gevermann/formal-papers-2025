module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism

/-!
# Ring M-Ideals: Core Definitions, Dichotomy Characterization, and M-Closed Ideals

Core definitions and lattice-theoretic characterizations for Blecher & Goswami,
*M-ideals: from Banach spaces to rings* (`arXiv:2504.14829v3`,
`paper.tex`), formulated on canonical `TwoSidedIdeal R` carriers over
possibly non-unital, possibly non-associative rings.

## Main declarations

* `Papers.arxiv_2504_14829.IsEssential`: essential two-sided ideals (`J ≠ ⊥` and `J ⊓ I ≠ ⊥`
  for every `I ≠ ⊥`), together with basic lattice closure properties.
* `Papers.arxiv_2504_14829.IsRelativelyIrreducible`: relatively irreducible two-sided ideals
  (`J ≤ I → K ≤ I → J ⊓ K = ⊥ → J = ⊥ ∨ K = ⊥`) and minimal-ideal specialization
  (`isRelativelyIrreducible_of_isAtom`).
* `Papers.arxiv_2504_14829.IsMIdeal`: ring `M`-ideals via finite families (`2 ≤ n`), binary
  intersection reductions (`isMIdeal_iff_two`, `isMIdeal_iff_two'`), inclusion of essential and
  minimal ideals (`IsEssential.isMIdeal`, `isMIdeal_of_isAtom`), and finite intersection stability
  (`IsMIdeal.inf`, `isMIdeal_finset_inf`).
* `Papers.arxiv_2504_14829.isMIdeal_iff_isEssential_or_isRelativelyIrreducible`: central
  dichotomy theorem characterizing `M`-ideals as essential or relatively irreducible ideals.
* `Papers.arxiv_2504_14829.IsEssentiallyClosed`, `Papers.arxiv_2504_14829.IsMClosed`,
  `Papers.arxiv_2504_14829.isMClosed_iff_isEssentiallyClosed_and_not_isRelativelyIrreducible`:
  essentially closed and `M`-closed ideals and their equivalence for proper ideals.
* `Papers.arxiv_2504_14829.IsMComplement`: `M`-complements of two-sided ideals (`N ⊓ N' = ⊥` and
  `IsMIdeal (N ⊔ N')`), plus order-isomorphism invariance of all predicates.

## Source correspondence

* `Definition \ref{mid}` (lines 102–107): `IsMIdeal`.
* `Proposition` (lines 122–133): `isMIdeal_iff_two`, `isMIdeal_iff_two'`.
* `Proposition \ref{eim}` (lines 155–161): `IsEssential.isMIdeal`.
* `Proposition \ref{bpmi}(1,6)` (lines 173, 186–187): `isMIdeal_bot`, `isMIdeal_of_isAtom`.
* `Proposition \ref{new}` (lines 208–219): `IsMIdeal.inf`, `isMIdeal_finset_inf`.
* `Definition` (lines 287–290): `IsRelativelyIrreducible`.
* `Theorem \ref{chmi}` (lines 292–304): `isMIdeal_iff_isEssential_or_isRelativelyIrreducible`.
* `Remark` (lines 306–308): `isRelativelyIrreducible_of_isAtom`.
* `Definition` (lines 358–360): `IsEssentiallyClosed`, `IsMClosed`.
* `Theorem \ref{charmuclosed}` (lines 362–375):
  `isMClosed_iff_isEssentiallyClosed_and_not_isRelativelyIrreducible`.
* `Definition` (lines 711–713): `IsMComplement`.
-/

public section

namespace Papers.arxiv_2504_14829

open TwoSidedIdeal

/-! ### 1. Essential, relatively irreducible, and ring M-ideals -/

section CorePredicates

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A two-sided ideal `J` of `R` is *essential* if `J ≠ ⊥` and `J ⊓ I ≠ ⊥` for every nonzero
two-sided ideal `I` of `R`. -/
def IsEssential (J : TwoSidedIdeal R) : Prop :=
  J ≠ ⊥ ∧ ∀ ⦃I : TwoSidedIdeal R⦄, I ≠ ⊥ → J ⊓ I ≠ ⊥

/-- Definitional expansion of `IsEssential`. -/
theorem isEssential_def {J : TwoSidedIdeal R} :
    IsEssential J ↔ J ≠ ⊥ ∧ ∀ ⦃I : TwoSidedIdeal R⦄, I ≠ ⊥ → J ⊓ I ≠ ⊥ :=
  Iff.rfl

/-- Equivalence characterization of `IsEssential`. -/
@[grind =]
theorem isEssential_iff {J : TwoSidedIdeal R} :
    IsEssential J ↔ J ≠ ⊥ ∧ ∀ ⦃I : TwoSidedIdeal R⦄, I ≠ ⊥ → J ⊓ I ≠ ⊥ :=
  Iff.rfl

/-- Every essential two-sided ideal is nonzero. -/
theorem IsEssential.ne_bot {J : TwoSidedIdeal R} (hJ : IsEssential J) : J ≠ ⊥ :=
  hJ.1

/-- An essential two-sided ideal intersects every nonzero two-sided ideal nontrivially. -/
theorem IsEssential.inf_ne_bot {J I : TwoSidedIdeal R} (hJ : IsEssential J) (hI : I ≠ ⊥) :
    J ⊓ I ≠ ⊥ :=
  hJ.2 hI

/-- If `J` is essential and `J ⊓ I = ⊥`, then `I = ⊥`. -/
theorem IsEssential.eq_bot_of_inf_eq_bot {J I : TwoSidedIdeal R} (hJ : IsEssential J)
    (hJI : J ⊓ I = ⊥) : I = ⊥ :=
  by_contra fun hI ↦ hJ.inf_ne_bot hI hJI

/-- Characterization of essentiality via vanishing intersections. -/
theorem isEssential_iff_inf_eq_bot {J : TwoSidedIdeal R} :
    IsEssential J ↔ J ≠ ⊥ ∧ ∀ ⦃I : TwoSidedIdeal R⦄, J ⊓ I = ⊥ → I = ⊥ :=
  ⟨fun hJ ↦ ⟨hJ.1, fun _ hJI ↦ hJ.eq_bot_of_inf_eq_bot hJI⟩,
    fun h ↦ ⟨h.1, fun _ hI hJI ↦ hI (h.2 hJI)⟩⟩

/-- Over a nontrivial ring, meeting every nonzero two-sided ideal nontrivially already forces
`J ≠ ⊥`. -/
theorem isEssential_iff_forall_inf_ne_bot [Nontrivial R] {J : TwoSidedIdeal R} :
    IsEssential J ↔ ∀ ⦃I : TwoSidedIdeal R⦄, I ≠ ⊥ → J ⊓ I ≠ ⊥ :=
  ⟨fun hJ ↦ hJ.2, fun h ↦ ⟨by simpa using h (top_ne_bot (α := TwoSidedIdeal R)), h⟩⟩

@[simp]
theorem not_isEssential_bot : ¬ IsEssential (⊥ : TwoSidedIdeal R) :=
  fun h ↦ h.ne_bot rfl

@[simp]
theorem isEssential_top [Nontrivial R] : IsEssential (⊤ : TwoSidedIdeal R) :=
  ⟨top_ne_bot, fun _ hI ↦ by simpa using hI⟩

/-- Any two-sided ideal containing an essential two-sided ideal is essential. -/
theorem IsEssential.mono {J K : TwoSidedIdeal R} (hJ : IsEssential J) (hJK : J ≤ K) :
    IsEssential K :=
  ⟨fun hK ↦ hJ.ne_bot (le_bot_iff.mp (hJK.trans_eq hK)),
    fun I hI hKI ↦ hJ.inf_ne_bot hI (le_bot_iff.mp ((inf_le_inf_right I hJK).trans_eq hKI))⟩

/-- The intersection of two essential two-sided ideals is essential. -/
theorem IsEssential.inf {J K : TwoSidedIdeal R} (hJ : IsEssential J) (hK : IsEssential K) :
    IsEssential (J ⊓ K) :=
  ⟨by simpa [inf_comm] using hK.inf_ne_bot hJ.ne_bot,
    fun I hI ↦ by rw [inf_assoc]; exact hJ.inf_ne_bot (hK.inf_ne_bot hI)⟩

/-- A binary intersection of two-sided ideals is essential if and only if both factors are
essential. -/
theorem isEssential_inf_iff {J K : TwoSidedIdeal R} :
    IsEssential (J ⊓ K) ↔ IsEssential J ∧ IsEssential K :=
  ⟨fun h ↦ ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun ⟨hJ, hK⟩ ↦ hJ.inf hK⟩

/-- A two-sided ideal `I` of `R` is *relatively irreducible* if whenever two-sided ideals
`J ≤ I` and `K ≤ I` satisfy `J ⊓ K = ⊥`, either `J = ⊥` or `K = ⊥`. -/
def IsRelativelyIrreducible (I : TwoSidedIdeal R) : Prop :=
  ∀ ⦃J K : TwoSidedIdeal R⦄, J ≤ I → K ≤ I → J ⊓ K = ⊥ → J = ⊥ ∨ K = ⊥

/-- Definitional expansion of `IsRelativelyIrreducible`. -/
theorem isRelativelyIrreducible_def {I : TwoSidedIdeal R} :
    IsRelativelyIrreducible I ↔
      ∀ ⦃J K : TwoSidedIdeal R⦄, J ≤ I → K ≤ I → J ⊓ K = ⊥ → J = ⊥ ∨ K = ⊥ :=
  Iff.rfl

@[grind =]
theorem isRelativelyIrreducible_iff {I : TwoSidedIdeal R} :
    IsRelativelyIrreducible I ↔
      ∀ ⦃J K : TwoSidedIdeal R⦄, J ≤ I → K ≤ I → J ⊓ K = ⊥ → J = ⊥ ∨ K = ⊥ :=
  Iff.rfl

/-- Any two nonzero two-sided sub-ideals of a relatively irreducible ideal meet nontrivially. -/
theorem IsRelativelyIrreducible.inf_ne_bot {I J K : TwoSidedIdeal R}
    (hI : IsRelativelyIrreducible I) (hJI : J ≤ I) (hKI : K ≤ I) (hJ : J ≠ ⊥) (hK : K ≠ ⊥) :
    J ⊓ K ≠ ⊥ :=
  fun hJK ↦ (hI hJI hKI hJK).elim hJ hK

/-- Characterization of relative irreducibility via nonzero sub-ideals. -/
theorem isRelativelyIrreducible_iff_inf_ne_bot {I : TwoSidedIdeal R} :
    IsRelativelyIrreducible I ↔
      ∀ ⦃J K : TwoSidedIdeal R⦄, J ≤ I → K ≤ I → J ≠ ⊥ → K ≠ ⊥ → J ⊓ K ≠ ⊥ :=
  ⟨fun hI _ _ hJI hKI hJ hK ↦ hI.inf_ne_bot hJI hKI hJ hK, fun h _ _ hJI hKI hJK ↦
    by_contra fun hne ↦ h hJI hKI (fun hJ ↦ hne (Or.inl hJ)) (fun hK ↦ hne (Or.inr hK)) hJK⟩

@[simp]
theorem isRelativelyIrreducible_bot : IsRelativelyIrreducible (⊥ : TwoSidedIdeal R) :=
  fun _ _ hJ _ _ ↦ Or.inl (le_bot_iff.mp hJ)

/-- Relative irreducibility passes downwards to smaller two-sided ideals. -/
theorem IsRelativelyIrreducible.mono {I I' : TwoSidedIdeal R}
    (hI' : IsRelativelyIrreducible I') (h : I ≤ I') : IsRelativelyIrreducible I :=
  fun _ _ hJ hK hJK ↦ hI' (hJ.trans h) (hK.trans h) hJK

/-- Every minimal nonzero two-sided ideal (`IsAtom I`) is relatively irreducible. -/
theorem isRelativelyIrreducible_of_isAtom {I : TwoSidedIdeal R} (hI : IsAtom I) :
    IsRelativelyIrreducible I := fun J K hJI hKI hJK ↦ by
  rcases hI.le_iff.mp hJI with rfl | rfl
  · exact Or.inl rfl
  · rcases hI.le_iff.mp hKI with rfl | rfl
    · exact Or.inr rfl
    · exact absurd (by simpa using hJK) hI.ne_bot

/-- A two-sided ideal `J` of `R` is a ring *`M`-ideal* if for every finite family of `n ≥ 2`
nonzero two-sided ideals `I : Fin n → TwoSidedIdeal R` with `⨅ k, I k ≠ ⊥` and
`∀ k, J ⊓ I k ≠ ⊥`, we have `J ⊓ (⨅ k, I k) ≠ ⊥`. -/
def IsMIdeal (J : TwoSidedIdeal R) : Prop :=
  ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ I : Fin n → TwoSidedIdeal R,
    (∀ k, I k ≠ ⊥) → (⨅ k, I k) ≠ ⊥ → (∀ k, J ⊓ I k ≠ ⊥) → J ⊓ (⨅ k, I k) ≠ ⊥

/-- Definitional expansion of `IsMIdeal`. -/
theorem isMIdeal_def {J : TwoSidedIdeal R} :
    IsMIdeal J ↔ ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ I : Fin n → TwoSidedIdeal R,
      (∀ k, I k ≠ ⊥) → (⨅ k, I k) ≠ ⊥ → (∀ k, J ⊓ I k ≠ ⊥) → J ⊓ (⨅ k, I k) ≠ ⊥ :=
  Iff.rfl

@[grind =]
theorem isMIdeal_iff {J : TwoSidedIdeal R} :
    IsMIdeal J ↔ ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ I : Fin n → TwoSidedIdeal R,
      (∀ k, I k ≠ ⊥) → (⨅ k, I k) ≠ ⊥ → (∀ k, J ⊓ I k ≠ ⊥) → J ⊓ (⨅ k, I k) ≠ ⊥ :=
  Iff.rfl

/-- Binary characterization of ring `M`-ideals without explicit `I₁ ≠ ⊥` and `I₂ ≠ ⊥` binders. -/
theorem isMIdeal_iff_two' {J : TwoSidedIdeal R} :
    IsMIdeal J ↔ ∀ ⦃I₁ I₂ : TwoSidedIdeal R⦄,
      I₁ ⊓ I₂ ≠ ⊥ → J ⊓ I₁ ≠ ⊥ → J ⊓ I₂ ≠ ⊥ → J ⊓ (I₁ ⊓ I₂) ≠ ⊥ := by
  refine ⟨fun hJ I₁ I₂ h₁₂ hJ₁ hJ₂ ↦ ?_, fun h n hn I hI hinf hJI ↦ ?_⟩
  · have hinf : (⨅ k, ![I₁, I₂] k) = I₁ ⊓ I₂ := by
      ext x; simp [mem_iInf, Fin.forall_fin_two, mem_inf]
    simpa [hinf] using hJ le_rfl ![I₁, I₂] (Fin.forall_fin_two.mpr
      ⟨fun (h0 : I₁ = ⊥) ↦ h₁₂ (by rw [h0, bot_inf_eq]),
       fun (h0 : I₂ = ⊥) ↦ h₁₂ (by rw [h0, inf_bot_eq])⟩)
      (by simpa [hinf] using h₁₂) (Fin.forall_fin_two.mpr ⟨hJ₁, hJ₂⟩)
  · induction n, hn using Nat.le_induction with
    | base =>
      rw [show (⨅ k : Fin 2, I k) = I 0 ⊓ I 1 by
        ext x; simp [mem_iInf, Fin.forall_fin_two, mem_inf]] at hinf ⊢
      exact h hinf (hJI 0) (hJI 1)
    | succ m _ ih =>
      rw [show (⨅ k : Fin (m + 1), I k) = (⨅ k : Fin m, I k.castSucc) ⊓ I (Fin.last m) by
        ext x; simp [mem_iInf, Fin.forall_fin_succ', mem_inf]] at hinf ⊢
      exact h hinf (ih (fun k ↦ I k.castSucc) (fun k ↦ hI k.castSucc)
        (fun h0 ↦ hinf (by rw [h0, bot_inf_eq])) (fun k ↦ hJI k.castSucc)) (hJI (Fin.last m))

/-- Equivalence between the finite-family definition of ring `M`-ideals and the binary condition on
pairs of nonzero two-sided ideals. -/
theorem isMIdeal_iff_two {J : TwoSidedIdeal R} :
    IsMIdeal J ↔ ∀ ⦃I₁ I₂ : TwoSidedIdeal R⦄,
      I₁ ≠ ⊥ → I₂ ≠ ⊥ → I₁ ⊓ I₂ ≠ ⊥ → J ⊓ I₁ ≠ ⊥ → J ⊓ I₂ ≠ ⊥ → J ⊓ (I₁ ⊓ I₂) ≠ ⊥ := by
  rw [isMIdeal_iff_two']
  exact ⟨fun h _ _ _ _ h₁₂ hJ₁ hJ₂ ↦ h h₁₂ hJ₁ hJ₂, fun h I₁ I₂ h₁₂ hJ₁ hJ₂ ↦
    h (fun h1 ↦ h₁₂ (by rw [h1, bot_inf_eq]))
      (fun h2 ↦ h₁₂ (by rw [h2, inf_bot_eq])) h₁₂ hJ₁ hJ₂⟩

/-- Applying the `M`-ideal property of `J` to a pair of ideals meeting `J` and each other. -/
theorem IsMIdeal.inf_ne_bot {J I₁ I₂ : TwoSidedIdeal R} (hJ : IsMIdeal J)
    (h₁₂ : I₁ ⊓ I₂ ≠ ⊥) (hJ₁ : J ⊓ I₁ ≠ ⊥) (hJ₂ : J ⊓ I₂ ≠ ⊥) : J ⊓ (I₁ ⊓ I₂) ≠ ⊥ :=
  isMIdeal_iff_two'.mp hJ h₁₂ hJ₁ hJ₂

/-- The zero ideal `⊥` is always an `M`-ideal. -/
@[simp]
theorem isMIdeal_bot : IsMIdeal (⊥ : TwoSidedIdeal R) :=
  isMIdeal_iff_two'.mpr fun _ _ _ hJ₁ _ ↦ absurd (bot_inf_eq _) hJ₁

/-- The improper ideal `⊤` is always an `M`-ideal. -/
@[simp]
theorem isMIdeal_top : IsMIdeal (⊤ : TwoSidedIdeal R) :=
  isMIdeal_iff_two'.mpr fun _ _ h₁₂ _ _ ↦ by simpa using h₁₂

/-- Every essential two-sided ideal of a ring is an `M`-ideal. -/
theorem IsEssential.isMIdeal {J : TwoSidedIdeal R} (hJ : IsEssential J) : IsMIdeal J :=
  isMIdeal_iff_two'.mpr fun _ _ h₁₂ _ _ ↦ hJ.inf_ne_bot h₁₂

/-- Every relatively irreducible two-sided ideal of a ring is an `M`-ideal. -/
theorem IsRelativelyIrreducible.isMIdeal {I : TwoSidedIdeal R} (hI : IsRelativelyIrreducible I) :
    IsMIdeal I := isMIdeal_iff_two'.mpr fun I₁ I₂ _ hI₁ hI₂ ↦ by
  rw [show I ⊓ (I₁ ⊓ I₂) = (I ⊓ I₁) ⊓ (I ⊓ I₂) by ext x; simp only [mem_inf]; tauto]
  exact hI.inf_ne_bot inf_le_left inf_le_left hI₁ hI₂

/-- Every minimal nonzero two-sided ideal (`IsAtom J`) of a ring is an `M`-ideal. -/
theorem isMIdeal_of_isAtom {J : TwoSidedIdeal R} (hJ : IsAtom J) : IsMIdeal J :=
  (isRelativelyIrreducible_of_isAtom hJ).isMIdeal

/-- The intersection of two `M`-ideals is an `M`-ideal. -/
theorem IsMIdeal.inf {J K : TwoSidedIdeal R} (hJ : IsMIdeal J) (hK : IsMIdeal K) :
    IsMIdeal (J ⊓ K) := isMIdeal_iff_two'.mpr fun I₁ I₂ h₁₂ hJK₁ hJK₂ ↦ by
  have hK₁₂ : (K ⊓ I₁) ⊓ I₂ ≠ ⊥ := by
    rw [inf_assoc]
    exact hK.inf_ne_bot h₁₂ (fun h0 ↦ hJK₁ (by rw [inf_assoc, h0, inf_bot_eq]))
      (fun h0 ↦ hJK₂ (by rw [inf_assoc, h0, inf_bot_eq]))
  simpa only [inf_assoc] using hJ.inf_ne_bot hK₁₂ (by rwa [← inf_assoc])
    fun h0 ↦ hJK₂ (le_bot_iff.mp ((inf_le_inf_right I₂ inf_le_left).trans_eq h0))

/-- The intersection of any finite collection of `M`-ideals of a ring is an `M`-ideal. -/
theorem isMIdeal_finset_inf {ι : Type*} (s : Finset ι) (f : ι → TwoSidedIdeal R)
    (hf : ∀ i ∈ s, IsMIdeal (f i)) : IsMIdeal (s.inf f) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.inf_insert]
    exact (hf a (Finset.mem_insert_self a s)).inf
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Dichotomy Characterization of Ring `M`-Ideals**: a two-sided ideal `I` of a (not necessarily
unital) ring `R` is an `M`-ideal if and only if either `I` is essential or `I` is relatively
irreducible. -/
theorem isMIdeal_iff_isEssential_or_isRelativelyIrreducible {I : TwoSidedIdeal R} :
    IsMIdeal I ↔ IsEssential I ∨ IsRelativelyIrreducible I := by
  refine ⟨fun hI ↦ ?_, fun h ↦ h.elim IsEssential.isMIdeal IsRelativelyIrreducible.isMIdeal⟩
  by_cases hess : IsEssential I
  · exact Or.inl hess
  · right
    by_cases hbot : I = ⊥
    · subst hbot; exact isRelativelyIrreducible_bot
    · have ⟨L, hL, hIL⟩ : ∃ L : TwoSidedIdeal R, L ≠ ⊥ ∧ I ⊓ L = ⊥ := by
        by_contra! h; exact hess ⟨hbot, h⟩
      rw [isRelativelyIrreducible_iff_inf_ne_bot]
      intro J K hJI hKI hJ hK
      have hJL : I ⊓ (J ⊔ L) = J := by
        rw [inf_comm, TwoSidedIdeal.sup_inf_assoc_of_le L hJI, inf_comm L I, hIL, sup_bot_eq]
      have hKL : I ⊓ (K ⊔ L) = K := by
        rw [inf_comm, TwoSidedIdeal.sup_inf_assoc_of_le L hKI, inf_comm L I, hIL, sup_bot_eq]
      have hJKL : (J ⊔ L) ⊓ (K ⊔ L) ≠ ⊥ := fun h0 ↦
        hL (le_bot_iff.mp ((le_inf le_sup_right le_sup_right).trans_eq h0))
      have hm := hI.inf_ne_bot hJKL (hJL.symm ▸ hJ) (hKL.symm ▸ hK)
      rwa [show I ⊓ ((J ⊔ L) ⊓ (K ⊔ L)) = (I ⊓ (J ⊔ L)) ⊓ (I ⊓ (K ⊔ L)) by
        ext x; simp only [mem_inf]; tauto, hJL, hKL] at hm

end CorePredicates

/-! ### 2. Transport along order isomorphisms of two-sided ideal lattices -/

section OrderIsoTransport

variable {R S : Type*} [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing S]

private theorem isEssential_of_orderIso (f : TwoSidedIdeal R ≃o TwoSidedIdeal S)
    {I : TwoSidedIdeal R} (hI : IsEssential I) : IsEssential (f I) :=
  ⟨by rw [← f.map_bot, f.injective.ne_iff]; exact hI.ne_bot, fun K hK ↦ by
    obtain ⟨K', rfl⟩ := f.surjective K
    rw [← f.map_inf, ← f.map_bot, f.injective.ne_iff]
    exact hI.inf_ne_bot (by rwa [← f.map_bot, f.injective.ne_iff] at hK)⟩

/-- Order isomorphisms of two-sided ideal lattices preserve and reflect essential ideals. -/
theorem isEssential_map_orderIso_iff (e : TwoSidedIdeal R ≃o TwoSidedIdeal S)
    (J : TwoSidedIdeal R) : IsEssential (e J) ↔ IsEssential J :=
  ⟨fun h ↦ by simpa using isEssential_of_orderIso e.symm h, fun h ↦ isEssential_of_orderIso e h⟩

private theorem isRelativelyIrreducible_of_orderIso (f : TwoSidedIdeal R ≃o TwoSidedIdeal S)
    {I : TwoSidedIdeal R} (hI : IsRelativelyIrreducible I) : IsRelativelyIrreducible (f I) :=
  fun J K hJ hK hJK ↦ by
    obtain ⟨J', rfl⟩ := f.surjective J
    obtain ⟨K', rfl⟩ := f.surjective K
    simpa only [← f.map_bot, f.injective.eq_iff] using hI (f.map_rel_iff.mp hJ)
      (f.map_rel_iff.mp hK) (f.injective (by rw [f.map_inf, hJK, f.map_bot]))

/-- Order isomorphisms of two-sided ideal lattices preserve and reflect relative irreducibility. -/
theorem isRelativelyIrreducible_map_orderIso_iff (e : TwoSidedIdeal R ≃o TwoSidedIdeal S)
    (I : TwoSidedIdeal R) : IsRelativelyIrreducible (e I) ↔ IsRelativelyIrreducible I :=
  ⟨fun h ↦ by simpa using isRelativelyIrreducible_of_orderIso e.symm h,
    fun h ↦ isRelativelyIrreducible_of_orderIso e h⟩

/-- Order isomorphisms of two-sided ideal lattices preserve and reflect the `M`-ideal property. -/
theorem isMIdeal_map_orderIso_iff (e : TwoSidedIdeal R ≃o TwoSidedIdeal S)
    (J : TwoSidedIdeal R) : IsMIdeal (e J) ↔ IsMIdeal J := by
  simp only [isMIdeal_iff_isEssential_or_isRelativelyIrreducible,
    isEssential_map_orderIso_iff, isRelativelyIrreducible_map_orderIso_iff]

end OrderIsoTransport

/-! ### 3. Pullbacks to ideals, essentially closed / M-closed ideals, and M-complements -/

section ClosedAndComplements

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Pullback of a two-sided ideal `I` of `R` to `J.toNonUnitalSubring` as a non-unital ring. -/
def subideal (J I : TwoSidedIdeal R) : TwoSidedIdeal J.toNonUnitalSubring :=
  I.comap (NonUnitalSubringClass.subtype J.toNonUnitalSubring)

/-- Definitional expansion of `subideal`. -/
theorem subideal_def (J I : TwoSidedIdeal R) :
    subideal J I = I.comap (NonUnitalSubringClass.subtype J.toNonUnitalSubring) := by
  rfl

@[simp, grind =]
theorem mem_subideal {J I : TwoSidedIdeal R} {x : J.toNonUnitalSubring} :
    x ∈ subideal J I ↔ (x : R) ∈ I :=
  Iff.rfl

@[simp]
theorem subideal_inf (J A B : TwoSidedIdeal R) :
    subideal J (A ⊓ B) = subideal J A ⊓ subideal J B := by
  ext x; simp [mem_inf]

@[simp]
theorem subideal_eq_bot_iff {J I : TwoSidedIdeal R} :
    subideal J I = ⊥ ↔ I ⊓ J = ⊥ := by
  simp only [eq_bot_iff, le_iff, Set.subset_def, SetLike.mem_coe, mem_subideal, mem_bot,
    mem_inf, Subtype.forall, mem_toNonUnitalSubring]
  exact ⟨fun h x ⟨hxI, hxJ⟩ ↦ congrArg Subtype.val (h x hxJ hxI),
    fun h x hxJ hxI ↦ Subtype.ext (h x ⟨hxI, hxJ⟩)⟩

theorem subideal_mono {J A B : TwoSidedIdeal R} (h : A ≤ B) :
    subideal J A ≤ subideal J B :=
  comap_le_comap _ h

@[simp]
theorem subideal_sup_of_le {J A B : TwoSidedIdeal R} (hA : A ≤ J) (hB : B ≤ J) :
    subideal J (A ⊔ B) = subideal J A ⊔ subideal J B := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (subideal_mono le_sup_left) (subideal_mono le_sup_right))
  rcases mem_sup.mp (mem_subideal.mp hx) with ⟨a, ha, b, hb, hab⟩
  have ha' : (⟨a, mem_toNonUnitalSubring.mpr (hA ha)⟩ : J.toNonUnitalSubring) ∈ subideal J A := ha
  have hb' : (⟨b, mem_toNonUnitalSubring.mpr (hB hb)⟩ : J.toNonUnitalSubring) ∈ subideal J B := hb
  have hsum : (⟨a, mem_toNonUnitalSubring.mpr (hA ha)⟩ : J.toNonUnitalSubring) +
      ⟨b, mem_toNonUnitalSubring.mpr (hB hb)⟩ = x := Subtype.ext hab
  exact hsum ▸ add_mem _ (mem_sup_left ha') (mem_sup_right hb')

/-- If `I ≤ J` is relatively irreducible as an ideal of `J.toNonUnitalSubring`, then `I` is
relatively irreducible as an ideal of `R`. -/
theorem IsRelativelyIrreducible.of_subideal {I J : TwoSidedIdeal R} (hIJ : I ≤ J)
    (h : IsRelativelyIrreducible (subideal J I)) : IsRelativelyIrreducible I :=
  fun A B hAI hBI hAB ↦ by
    have hinf' : subideal J A ⊓ subideal J B = ⊥ := by
      rw [← subideal_inf, hAB, subideal_eq_bot_iff, bot_inf_eq]
    rcases h (subideal_mono hAI) (subideal_mono hBI) hinf' with hA0 | hB0
    · exact Or.inl (by rwa [subideal_eq_bot_iff, inf_eq_left.mpr (hAI.trans hIJ)] at hA0)
    · exact Or.inr (by rwa [subideal_eq_bot_iff, inf_eq_left.mpr (hBI.trans hIJ)] at hB0)

private def topSubringEquiv : (⊤ : TwoSidedIdeal R).toNonUnitalSubring ≃+* R where
  toFun x := x.1
  invFun x := ⟨x, mem_toNonUnitalSubring.mpr (mem_top R)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem mapTwoSidedIdeal_topSubringEquiv_subideal (I : TwoSidedIdeal R) :
    (topSubringEquiv (R := R)).mapTwoSidedIdeal (subideal ⊤ I) = I := by
  ext x; simp [RingEquiv.mapTwoSidedIdeal_apply, subideal_def, mem_comap]; rfl

@[simp]
theorem isEssential_subideal_top_iff {I : TwoSidedIdeal R} :
    IsEssential (subideal (⊤ : TwoSidedIdeal R) I) ↔ IsEssential I := by
  rw [← isEssential_map_orderIso_iff (topSubringEquiv (R := R)).mapTwoSidedIdeal,
    mapTwoSidedIdeal_topSubringEquiv_subideal]

@[simp]
theorem isRelativelyIrreducible_subideal_top_iff {I : TwoSidedIdeal R} :
    IsRelativelyIrreducible (subideal (⊤ : TwoSidedIdeal R) I) ↔ IsRelativelyIrreducible I := by
  rw [← isRelativelyIrreducible_map_orderIso_iff (topSubringEquiv (R := R)).mapTwoSidedIdeal,
    mapTwoSidedIdeal_topSubringEquiv_subideal]

@[simp]
theorem isMIdeal_subideal_top_iff {I : TwoSidedIdeal R} :
    IsMIdeal (subideal (⊤ : TwoSidedIdeal R) I) ↔ IsMIdeal I := by
  rw [← isMIdeal_map_orderIso_iff (topSubringEquiv (R := R)).mapTwoSidedIdeal,
    mapTwoSidedIdeal_topSubringEquiv_subideal]

/-- A two-sided ideal `I` is *essentially closed* in `R` if whenever `I ≤ J` and `I` is an
essential ideal of `J`, we have `I = J`. -/
def IsEssentiallyClosed (I : TwoSidedIdeal R) : Prop :=
  ∀ ⦃J : TwoSidedIdeal R⦄, I ≤ J → IsEssential (subideal J I) → I = J

/-- Definitional expansion of `IsEssentiallyClosed`. -/
theorem isEssentiallyClosed_def {I : TwoSidedIdeal R} :
    IsEssentiallyClosed I ↔ ∀ ⦃J : TwoSidedIdeal R⦄, I ≤ J → IsEssential (subideal J I) → I = J :=
  Iff.rfl

@[grind =]
theorem isEssentiallyClosed_iff {I : TwoSidedIdeal R} :
    IsEssentiallyClosed I ↔ ∀ ⦃J : TwoSidedIdeal R⦄, I ≤ J → IsEssential (subideal J I) → I = J :=
  Iff.rfl

@[simp]
theorem isEssentiallyClosed_top : IsEssentiallyClosed (⊤ : TwoSidedIdeal R) :=
  fun _ hJ _ ↦ (top_le_iff.mp hJ).symm

/-- A two-sided ideal `I` is *`M`-closed* in `R` if whenever `I ≤ J` and `I` is an `M`-ideal of
`J`, we have `I = J`. -/
def IsMClosed (I : TwoSidedIdeal R) : Prop :=
  ∀ ⦃J : TwoSidedIdeal R⦄, I ≤ J → IsMIdeal (subideal J I) → I = J

/-- Definitional expansion of `IsMClosed`. -/
theorem isMClosed_def {I : TwoSidedIdeal R} :
    IsMClosed I ↔ ∀ ⦃J : TwoSidedIdeal R⦄, I ≤ J → IsMIdeal (subideal J I) → I = J :=
  Iff.rfl

@[grind =]
theorem isMClosed_iff {I : TwoSidedIdeal R} :
    IsMClosed I ↔ ∀ ⦃J : TwoSidedIdeal R⦄, I ≤ J → IsMIdeal (subideal J I) → I = J :=
  Iff.rfl

@[simp]
theorem isMClosed_top : IsMClosed (⊤ : TwoSidedIdeal R) :=
  fun _ hJ _ ↦ (top_le_iff.mp hJ).symm

/-- Every `M`-closed two-sided ideal is essentially closed. -/
theorem IsMClosed.isEssentiallyClosed {I : TwoSidedIdeal R} (hI : IsMClosed I) :
    IsEssentiallyClosed I :=
  fun _ hIJ hess ↦ hI hIJ hess.isMIdeal

/-- A proper `M`-closed two-sided ideal is not an `M`-ideal of `R`. -/
theorem IsMClosed.not_isMIdeal_of_ne_top {I : TwoSidedIdeal R} (hI : IsMClosed I) (hne : I ≠ ⊤) :
    ¬ IsMIdeal I :=
  fun hm ↦ hne (hI le_top (isMIdeal_subideal_top_iff.mpr hm))

/-- **Characterization of Proper `M`-Closed Ideals**: a proper two-sided ideal `I ≠ ⊤` of `R` is
`M`-closed if and only if `I` is essentially closed and not relatively irreducible. -/
theorem isMClosed_iff_isEssentiallyClosed_and_not_isRelativelyIrreducible {I : TwoSidedIdeal R}
    (hne : I ≠ ⊤) :
    IsMClosed I ↔ IsEssentiallyClosed I ∧ ¬ IsRelativelyIrreducible I := by
  refine ⟨fun hI ↦ ⟨hI.isEssentiallyClosed,
      fun hirr ↦ hI.not_isMIdeal_of_ne_top hne hirr.isMIdeal⟩, ?_⟩
  rintro ⟨hecl, hnirr⟩ J hIJ hm
  rcases isMIdeal_iff_isEssential_or_isRelativelyIrreducible.mp hm with hess | hirr
  · exact hecl hIJ hess
  · exact absurd (hirr.of_subideal hIJ) hnirr

/-- A two-sided ideal `N'` of `R` is an *`M`-complement* of `N` if `N ⊓ N' = ⊥` and `N ⊔ N'` is
an `M`-ideal of `R`. -/
def IsMComplement (N N' : TwoSidedIdeal R) : Prop :=
  N ⊓ N' = ⊥ ∧ IsMIdeal (N ⊔ N')

/-- Definitional expansion of `IsMComplement`. -/
theorem isMComplement_def {N N' : TwoSidedIdeal R} :
    IsMComplement N N' ↔ N ⊓ N' = ⊥ ∧ IsMIdeal (N ⊔ N') :=
  Iff.rfl

/-- Equivalence characterization of `IsMComplement`. -/
@[grind =]
theorem isMComplement_iff {N N' : TwoSidedIdeal R} :
    IsMComplement N N' ↔ N ⊓ N' = ⊥ ∧ IsMIdeal (N ⊔ N') :=
  Iff.rfl

/-- Symmetry of the `M`-complement relation. -/
theorem IsMComplement.symm {N N' : TwoSidedIdeal R} (h : IsMComplement N N') :
    IsMComplement N' N :=
  ⟨by rw [inf_comm, h.1], by rw [sup_comm]; exact h.2⟩

/-- Commutativity equivalence for `IsMComplement`. -/
theorem isMComplement_comm {N N' : TwoSidedIdeal R} :
    IsMComplement N N' ↔ IsMComplement N' N :=
  ⟨IsMComplement.symm, IsMComplement.symm⟩

@[simp]
theorem isMComplement_bot_right_iff {N : TwoSidedIdeal R} :
    IsMComplement N ⊥ ↔ IsMIdeal N := by
  simp [isMComplement_def]

@[simp]
theorem isMComplement_bot_left_iff {N : TwoSidedIdeal R} :
    IsMComplement ⊥ N ↔ IsMIdeal N := by
  simp [isMComplement_def]

@[simp]
theorem isMComplement_top_right_iff {N : TwoSidedIdeal R} :
    IsMComplement N ⊤ ↔ N = ⊥ := by
  simp [isMComplement_def, isMIdeal_top]

@[simp]
theorem isMComplement_top_left_iff {N : TwoSidedIdeal R} :
    IsMComplement ⊤ N ↔ N = ⊥ := by
  simp [isMComplement_def, isMIdeal_top]

/-- Order isomorphisms of two-sided ideal lattices preserve and reflect `M`-complements. -/
theorem isMComplement_map_orderIso_iff {S : Type*} [NonUnitalNonAssocRing S]
    (e : TwoSidedIdeal R ≃o TwoSidedIdeal S) (N N' : TwoSidedIdeal R) :
    IsMComplement (e N) (e N') ↔ IsMComplement N N' := by
  simp only [isMComplement_def, ← e.map_inf, ← e.map_sup, ← e.map_bot,
    e.injective.eq_iff, isMIdeal_map_orderIso_iff]

end ClosedAndComplements

end Papers.arxiv_2504_14829

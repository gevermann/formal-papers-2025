module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Reductions
public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.SourcesTriangles

/-!
# Undecidability of Weak Near-Unanimity Polymorphism Meta-Problems

This module formalizes Section 6.6 of Larrauri (`arXiv:2504.04639`, `main.tex:2843-3128`), proving
items (2)(i)–(iv) of **Theorem `th:minor_identities_main`**:

- The ordered-partition minion `W_k` (`wnuRawMinion`).
- A public Case-1 disproof (`wnuLiteralEquiv_iff_eq`, `not_exists_isWNU_wnuLiteralMinion`,
  `le_wnu_literal_refutation`) showing that the literal equivalence relation `~_k` written at
  `main.tex:2858-2860` collapses to equality for every `k ≥ 3`, so the literal quotient has no
  `k`-ary WNU element.
- The repaired equivalence relation `≈_k` (`WNUEquiv`, matching the proof at `main.tex:2871-2873`),
  quotient `overline{W}_k` (`wnuMinion`), and disjoint union `overline{W} = ⨆_{k ≥ 3} overline{W}_k`
  (`allWnuMinion`).
- **Lemma `le:wnu`** (`hasMinionHom_wnuMinion_iff`) and **Corollary `le:minion_all_wnus`**
  (`hasMinionHom_allWnuMinion_iff`).
- The finite rank-`2` description `wnuDesc = {D_0, D_1, D_*}`, grid interpretation `wnuGridInterp`,
  triangular-slice interpretation `wnuTriInterp` (both internal at arity `4`, Claims 1–6), and
  finite-sum helpers `wnuSumFin2`, `wnuSumFin3`, `wnuSumFin4`.
- **Theorem `th:minor_identities_main` (2)(i)–(iv)**: undecidability of deciding, for finite
  templates `(A, B)` with `|A| ≤ 3` (specifically `A = K_3^4`), whether `Pol(A, B)` contains WNU
  polymorphisms of (i) all arities `k ≥ 3`, (ii) some arity `k ≥ 3`, (iii) all but finitely many
  arities `k ≥ 3`, or (iv) infinitely many arities `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2504_04639

section WNUMinions

/-- Expand a sum over `Fin (2 : ℕ+)`. -/
theorem wnuSumFin2 (f : Fin (2 : ℕ+) → ℕ) :
    ∑ i : Fin (2 : ℕ+), f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two f

/-- Expand a sum over `Fin (3 : ℕ+)`. -/
theorem wnuSumFin3 (f : Fin (3 : ℕ+) → ℕ) :
    ∑ i : Fin (3 : ℕ+), f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

/-- Expand a sum over `Fin (4 : ℕ+)`. -/
theorem wnuSumFin4 (f : Fin (4 : ℕ+) → ℕ) :
    ∑ i : Fin (4 : ℕ+), f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
  Fin.sum_univ_four f

/-! ### Ordered-Partition Minion `W_k` (`main.tex:2848-2858`) -/

/-- Index type of WNU arities `k ≥ 3`. -/
abbrev WNUIdx : Type := { k : ℕ // 3 ≤ k }

/-- Positive arity associated to a WNU index `k ≥ 3`. -/
@[expose] def WNUIdx.pnat (q : WNUIdx) : ℕ+ := ⟨q.val, by have := q.prop; omega⟩

/-- An `n`-ary ordered partition of `Fin k` (`main.tex:2849-2855`). -/
@[ext] structure WNUPart (k : ℕ) (n : ℕ+) where
  /-- The `i`-th block of the ordered partition. -/
  part : Fin n → Finset (Fin k)
  /-- The blocks cover all of `Fin k`. -/
  cover : ∀ x : Fin k, ∃ i : Fin n, x ∈ part i
  /-- Distinct blocks are pairwise disjoint. -/
  disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (part i) (part j)

/-- Ordered partition of `Fin k` induced by a labeling `f : Fin k → Fin n`. -/
def WNUPart.ofFun {k : ℕ} {n : ℕ+} (f : Fin k → Fin n) : WNUPart k n where
  part i := Finset.univ.filter (fun x => f x = i)
  cover x := ⟨f x, by simp⟩
  disjoint i j hij := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hij (hx1.symm.trans hx2)

/-- The unique block index containing `x : Fin k`. -/
noncomputable def WNUPart.indexOf {k : ℕ} {n : ℕ+}
    (ω : WNUPart k n) (x : Fin k) : Fin n :=
  Classical.choose (ω.cover x)

/-- Membership in `ω.part i` is equivalent to `ω.indexOf x = i`. -/
theorem WNUPart.mem_part_iff {k : ℕ} {n : ℕ+}
    (ω : WNUPart k n) (x : Fin k) (i : Fin n) :
    x ∈ ω.part i ↔ ω.indexOf x = i := by
  have hmem : x ∈ ω.part (ω.indexOf x) := Classical.choose_spec (ω.cover x)
  constructor
  · intro hx
    by_contra hne
    exact Finset.disjoint_left.mp (ω.disjoint _ _ hne) hmem hx
  · rintro rfl; exact hmem

/-- `WNUPart.ofFun` inverts `indexOf`. -/
theorem WNUPart.ofFun_indexOf {k : ℕ} {n : ℕ+} (ω : WNUPart k n) :
    WNUPart.ofFun ω.indexOf = ω := by
  ext i x
  simp [WNUPart.ofFun, ω.mem_part_iff]

/-- `indexOf` inverts `WNUPart.ofFun`. -/
theorem WNUPart.indexOf_ofFun {k : ℕ} {n : ℕ+} (f : Fin k → Fin n) (x : Fin k) :
    (WNUPart.ofFun f).indexOf x = f x := by
  rw [← (WNUPart.ofFun f).mem_part_iff]
  simp [WNUPart.ofFun]

/-- Sum of block cardinalities of an ordered partition of `Fin k` equals `k`. -/
theorem WNUPart.sum_card {k : ℕ} {n : ℕ+} (ω : WNUPart k n) :
    ∑ i : Fin n, (ω.part i).card = k := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) ω.part :=
    fun i _ j _ hij => ω.disjoint i j hij
  have hbi : Finset.univ.biUnion ω.part = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact ω.cover x
  rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_fin]

/-- Minoring on ordered partitions: `(ω^π)(j) = ⋃_{i ∈ π⁻¹(j)} ω(i)` (`main.tex:2856-2858`). -/
def WNUPart.minor {k : ℕ} {n m : ℕ+}
    (ω : WNUPart k n) (π : Fin n → Fin m) : WNUPart k m where
  part j := (Finset.univ.filter (fun i : Fin n => π i = j)).biUnion ω.part
  cover x := by
    obtain ⟨i, hi⟩ := ω.cover x
    exact ⟨π i, Finset.mem_biUnion.mpr ⟨i, by simp, hi⟩⟩
  disjoint j₁ j₂ hne := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i₁, hi₁, hxi₁⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨i₂, hi₂, hxi₂⟩ := Finset.mem_biUnion.mp hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have heq : i₁ = i₂ := by
      by_contra hne'
      exact Finset.disjoint_left.mp (ω.disjoint _ _ hne') hxi₁ hxi₂
    exact hne (hi₁.symm.trans (heq ▸ hi₂))

/-- Minoring composes directly with `indexOf`. -/
theorem WNUPart.indexOf_minor {k : ℕ} {n m : ℕ+}
    (ω : WNUPart k n) (π : Fin n → Fin m) (x : Fin k) :
    (ω.minor π).indexOf x = π (ω.indexOf x) := by
  rw [← (ω.minor π).mem_part_iff]
  exact Finset.mem_biUnion.mpr ⟨ω.indexOf x, by simp, (ω.mem_part_iff x _).mpr rfl⟩

/-- Minoring acts by composition on `WNUPart.ofFun`. -/
theorem WNUPart.ofFun_minor {k : ℕ} {n m : ℕ+}
    (f : Fin k → Fin n) (π : Fin n → Fin m) :
    (WNUPart.ofFun f).minor π = WNUPart.ofFun (π ∘ f) := by
  rw [← (WNUPart.ofFun (π ∘ f)).ofFun_indexOf, ← ((WNUPart.ofFun f).minor π).ofFun_indexOf]
  congr 1; funext x
  simp [WNUPart.indexOf_minor, WNUPart.indexOf_ofFun]

/-- Card of a minored block is the sum of cards of preimage blocks. -/
theorem WNUPart.card_minor {k : ℕ} {n m : ℕ+}
    (ω : WNUPart k n) (π : Fin n → Fin m) (j : Fin m) :
    ((ω.minor π).part j).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => π i = j), (ω.part i).card :=
  Finset.card_biUnion fun i₁ _ i₂ _ hne => ω.disjoint i₁ i₂ hne

/-- The auxiliary ordered-partition minion `W_k` (`main.tex:2848-2858`). -/
@[expose] def wnuRawMinion (k : ℕ) : Minion where
  Elem n := WNUPart k n
  minor ω π := ω.minor π
  minor_id ω := by rw [← ω.ofFun_indexOf, WNUPart.ofFun_minor]; rfl
  minor_comp ω π₁ π₂ := by
    rw [← ω.ofFun_indexOf, WNUPart.ofFun_minor, WNUPart.ofFun_minor, WNUPart.ofFun_minor]; rfl

/-! ### Case-1 Disproof of the Literal Relation `~_k` (`main.tex:2858-2865`) -/

/-- The literal relation `~_k` stated at `main.tex:2858-2860`: for every `π : Fin n → Fin 2`,
either `γ^π = ω^π` or `|γ^π(0)| = |ω^π(0)| = 1`. -/
@[expose] def WNULiteralEquiv {k : ℕ} {n : ℕ+} (γ ω : WNUPart k n) : Prop :=
  ∀ π : Fin n → Fin (2 : ℕ+),
    γ.minor π = ω.minor π ∨
      ((γ.minor π).part ⟨0, by decide⟩).card = 1 ∧
      ((ω.minor π).part ⟨0, by decide⟩).card = 1

/-- For every `k ≥ 3`, the literal relation `~_k` (`main.tex:2858-2860`) collapses to equality on
every arity `n`. -/
theorem wnuLiteralEquiv_iff_eq {k : ℕ} (hk : 3 ≤ k) {n : ℕ+} (γ ω : WNUPart k n) :
    WNULiteralEquiv γ ω ↔ γ = ω := by
  constructor
  · intro h
    have hnon : ∀ i : Fin n, (γ.part i).card ≠ k - 1 → γ.part i = ω.part i := by
      intro i hne
      let π : Fin n → Fin (2 : ℕ+) :=
        fun j => if j = i then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have h1 : (γ.minor π).part ⟨1, by decide⟩ = γ.part i := by
        ext x; simp [WNUPart.minor, π]
      have h1' : (ω.minor π).part ⟨1, by decide⟩ = ω.part i := by
        ext x; simp [WNUPart.minor, π]
      have hsum := (γ.minor π).sum_card
      rw [wnuSumFin2, h1] at hsum
      rcases h π with heq | ⟨hc, _⟩
      · rw [← h1, ← h1', heq]
      · omega
    ext i x
    by_cases hi : (γ.part i).card = k - 1
    · have hother : ∀ j : Fin n, j ≠ i → γ.part j = ω.part j := by
        intro j hj
        apply hnon j
        have hsum := γ.sum_card
        have hle : (γ.part i).card + (γ.part j).card ≤ ∑ t : Fin n, (γ.part t).card := by
          rw [← Finset.sum_pair (f := fun t => (γ.part t).card) hj.symm]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        omega
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := ω.cover x
        by_cases hji : j = i
        · exact hji ▸ hj
        · rw [← hother j hji] at hj
          exact (Finset.disjoint_left.mp (γ.disjoint i j (Ne.symm hji)) hx hj).elim
      · intro hx
        obtain ⟨j, hj⟩ := γ.cover x
        by_cases hji : j = i
        · exact hji ▸ hj
        · rw [hother j hji] at hj
          exact (Finset.disjoint_left.mp (ω.disjoint i j (Ne.symm hji)) hx hj).elim
    · rw [hnon i hi]
  · rintro rfl π; exact .inl rfl

/-- Setoid of the literal relation `~_k` (`main.tex:2858-2860`) for `k ≥ 3`. -/
@[expose] def wnuLiteralSetoid (k : ℕ) (hk : 3 ≤ k) (n : ℕ+) : Setoid (WNUPart k n) where
  r := WNULiteralEquiv
  iseqv :=
    { refl := fun ω => (wnuLiteralEquiv_iff_eq hk ω ω).mpr rfl
      symm := fun h =>
        (wnuLiteralEquiv_iff_eq hk _ _).mpr ((wnuLiteralEquiv_iff_eq hk _ _).mp h).symm
      trans := fun h1 h2 => (wnuLiteralEquiv_iff_eq hk _ _).mpr
        (((wnuLiteralEquiv_iff_eq hk _ _).mp h1).trans ((wnuLiteralEquiv_iff_eq hk _ _).mp h2)) }

/-- The literal quotient minion `W_k / ~_k` (`main.tex:2858-2860`) for `k ≥ 3`. -/
@[expose] def wnuLiteralMinion (k : ℕ) (hk : 3 ≤ k) : Minion where
  Elem n := Quotient (wnuLiteralSetoid k hk n)
  minor q π := Quotient.liftOn q (fun ω => Quotient.mk _ (ω.minor π))
    (fun _ _ h => Quotient.sound ((wnuLiteralEquiv_iff_eq hk _ _).mpr
      (congrArg (fun x : WNUPart k _ => x.minor π) ((wnuLiteralEquiv_iff_eq hk _ _).mp h))))
  minor_id q := Quotient.inductionOn q fun ω => congrArg (Quotient.mk _)
    ((wnuRawMinion k).minor_id ω)
  minor_comp q π₁ π₂ := Quotient.inductionOn q fun ω => congrArg (Quotient.mk _)
    ((wnuRawMinion k).minor_comp ω π₁ π₂)

/-- For every `k ≥ 3`, the literal quotient `W_k / ~_k` contains no `k`-ary WNU element. -/
theorem not_exists_isWNU_wnuLiteralMinion (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ f : (wnuLiteralMinion k hk).Elem ⟨k, by omega⟩, (wnuLiteralMinion k hk).IsWNU f := by
  rintro ⟨f, hf⟩
  obtain ⟨ω, rfl⟩ := Quotient.exists_rep f
  have hpart : ∀ i j : Fin (⟨k, by omega⟩ : ℕ+), ω.part i = ω.part j := by
    intro i j
    have heq := (wnuLiteralEquiv_iff_eq hk _ _).mp (Quotient.exact (hf i j))
    have h0 := congrArg (fun x : WNUPart k 2 => x.part ⟨0, by decide⟩) heq
    have hi : (ω.minor (wnuMap i)).part ⟨0, by decide⟩ = ω.part i := by
      ext x
      simp only [WNUPart.minor, Finset.mem_biUnion]
      constructor
      · rintro ⟨t, ht, hxt⟩
        exact (wnuMap_eq_zero_iff (n := ⟨k, by omega⟩) i t).mp (Finset.mem_filter.mp ht).2 ▸ hxt
      · intro hx
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wnuMap_self i⟩, hx⟩
    have hj : (ω.minor (wnuMap j)).part ⟨0, by decide⟩ = ω.part j := by
      ext x
      simp only [WNUPart.minor, Finset.mem_biUnion]
      constructor
      · rintro ⟨t, ht, hxt⟩
        exact (wnuMap_eq_zero_iff (n := ⟨k, by omega⟩) j t).mp (Finset.mem_filter.mp ht).2 ▸ hxt
      · intro hx
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, wnuMap_self j⟩, hx⟩
    rwa [hi, hj] at h0
  have hempty : ∀ i : Fin (⟨k, by omega⟩ : ℕ+), ω.part i = ∅ := by
    intro i
    let j : Fin (⟨k, by omega⟩ : ℕ+) :=
      if i.val = 0 then ⟨1, by change 1 < k; omega⟩ else ⟨0, by change 0 < k; omega⟩
    have hij : i ≠ j := by
      intro h; have hv := congrArg Fin.val h; dsimp only [j] at hv
      split_ifs at hv with h0
      · change i.val = 1 at hv; omega
      · change i.val = 0 at hv; omega
    have hdisj := ω.disjoint i j hij
    rw [← hpart i j] at hdisj
    exact disjoint_self.mp hdisj
  have hsum := ω.sum_card
  simp [hempty] at hsum
  omega

/-- **Public Case-1 disproof of Lemma `le:wnu` under the literal relation `~_k`**
(`main.tex:2858-2865`): for every `k ≥ 3` (in particular prime `k = 3`), the literal quotient
`W_k / ~_k` admits a minion homomorphism to itself (the identity) while containing no `k`-ary
WNU element. -/
theorem le_wnu_literal_refutation (k : ℕ) (hk : 3 ≤ k) :
    HasMinionHom (wnuLiteralMinion k hk) (wnuLiteralMinion k hk) ∧
    ¬ ∃ f : (wnuLiteralMinion k hk).Elem ⟨k, by omega⟩, (wnuLiteralMinion k hk).IsWNU f :=
  ⟨⟨MinionHom.id _⟩, not_exists_isWNU_wnuLiteralMinion k hk⟩

/-! ### Repaired Equivalence `≈_k`, Quotient `overline{W}_k`, and `le:wnu` (`main.tex:2862-2883`) -/

/-- The repaired WNU equivalence relation `≈_k` on `W_k(n)`, matching the characterization used in
Larrauri's proof of Lemma `le:wnu` (`main.tex:2871-2873`): two ordered partitions of `Fin k` are
equivalent iff they are equal or share a singleton block at some index `i` and a `(k - 1)`-block at
some distinct index `j`. -/
@[expose] def WNUEquiv {k : ℕ} {n : ℕ+} (γ ω : WNUPart k n) : Prop :=
  γ = ω ∨ ∃ i j : Fin n, i ≠ j ∧
    (γ.part i).card = 1 ∧ (ω.part i).card = 1 ∧
    (γ.part j).card = k - 1 ∧ (ω.part j).card = k - 1

private theorem WNUPart.other_empty {k : ℕ} (hk : 2 ≤ k) {n : ℕ+} (γ : WNUPart k n)
    {i j : Fin n} (hij : i ≠ j) (hi : (γ.part i).card = 1) (hj : (γ.part j).card = k - 1)
    {t : Fin n} (hti : t ≠ i) (htj : t ≠ j) : γ.part t = ∅ := by
  have hsum := γ.sum_card
  have hsub : ({i, j, t} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u : Fin n => (γ.part u).card)
    hsub fun _ _ _ => Nat.zero_le _
  have hcard3 : ∑ u ∈ ({i, j, t} : Finset (Fin n)), (γ.part u).card =
      (γ.part i).card + (γ.part j).card + (γ.part t).card := by
    rw [Finset.sum_insert (by simp [hij, hti.symm]),
      Finset.sum_insert (by simp [htj.symm]), Finset.sum_singleton, add_assoc]
  rw [hcard3, hi, hj, hsum] at hle
  exact Finset.card_eq_zero.mp (by omega)

/-- `WNUEquiv` preserves all block cardinalities for `k ≥ 2`. -/
theorem WNUEquiv.card_eq {k : ℕ} (hk : 2 ≤ k) {n : ℕ+}
    {γ ω : WNUPart k n} (h : WNUEquiv γ ω) (t : Fin n) :
    (γ.part t).card = (ω.part t).card := by
  rcases h with rfl | ⟨i, j, hij, hgi, hwi, hgj, hwj⟩
  · rfl
  · by_cases hti : t = i
    · subst hti; rw [hgi, hwi]
    · by_cases htj : t = j
      · subst htj; rw [hgj, hwj]
      · rw [γ.other_empty hk hij hgi hgj hti htj, ω.other_empty hk hij hwi hwj hti htj]

/-- Setoid induced by the repaired equivalence `WNUEquiv` on `W_k(n)` for `k ≥ 2`. -/
@[expose] def wnuSetoid (k : ℕ) (hk : 2 ≤ k) (n : ℕ+) : Setoid (WNUPart k n) where
  r := WNUEquiv
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun h => by
        rcases h with rfl | ⟨i, j, hij, h1, h2, h3, h4⟩
        · exact .inl rfl
        · exact .inr ⟨i, j, hij, h2, h1, h4, h3⟩
      trans := fun {a b c} h1 h2 => by
        rcases h1 with rfl | ⟨i₁, j₁, hij₁, ha1, hb1, ha2, hb2⟩
        · exact h2
        · rcases h2 with rfl | ⟨i₂, j₂, hij₂, hb1', hc1, hb2', hc2⟩
          · exact .inr ⟨i₁, j₁, hij₁, ha1, hb1, ha2, hb2⟩
          · by_cases hk3 : 3 ≤ k
            · have hiEq : i₁ = i₂ := by
                by_contra hne
                by_cases h12 : i₁ = j₂
                · subst h12; omega
                · have := b.other_empty hk hij₂ hb1' hb2' hne h12
                  rw [this] at hb1; simp at hb1
              have hjEq : j₁ = j₂ := by
                by_contra hne
                by_cases h21 : j₁ = i₂
                · subst h21; omega
                · have := b.other_empty hk hij₂ hb1' hb2' h21 hne
                  rw [this] at hb2; simp at hb2; omega
              subst hiEq hjEq
              exact .inr ⟨i₁, j₁, hij₁, ha1, hc1, ha2, hc2⟩
            · have hk2 : k = 2 := by omega
              subst hk2
              have hmemI : i₁ = i₂ ∨ i₁ = j₂ := by
                by_contra hne; push Not at hne
                have := b.other_empty (by omega) hij₂ hb1' hb2' hne.1 hne.2
                rw [this] at hb1; simp at hb1
              have hmemJ : j₁ = i₂ ∨ j₁ = j₂ := by
                by_contra hne; push Not at hne
                have := b.other_empty (by omega) hij₂ hb1' hb2' hne.1 hne.2
                rw [this] at hb2; simp at hb2
              rcases hmemI with rfl | rfl <;> rcases hmemJ with rfl | rfl
              · exact (hij₁ rfl).elim
              · exact .inr ⟨i₁, j₁, hij₁, ha1, hc1, ha2, hc2⟩
              · exact .inr ⟨i₁, j₁, hij₁, ha1, hc2, ha2, hc1⟩
              · exact (hij₁ rfl).elim }

/-- Compatibility of `WNUEquiv` with minoring for `k ≥ 2`. -/
theorem WNUEquiv.minor {k : ℕ} (hk : 2 ≤ k) {n m : ℕ+}
    {γ ω : WNUPart k n} (h : WNUEquiv γ ω) (π : Fin n → Fin m) :
    WNUEquiv (γ.minor π) (ω.minor π) := by
  rcases h with rfl | ⟨i, j, hij, hgi, hwi, hgj, hwj⟩
  · exact .inl rfl
  · by_cases hpi : π i = π j
    · refine .inl ?_
      ext b x
      by_cases hb : b = π i
      · subst hb
        have hmem : ∀ (u : WNUPart k n), (u.part i).card = 1 → (u.part j).card = k - 1 →
            x ∈ (u.minor π).part (π i) := fun u hui huj => by
          obtain ⟨t, ht⟩ := u.cover x
          have htu : t = i ∨ t = j := by
            by_contra hne; push Not at hne
            rw [u.other_empty hk hij hui huj hne.1 hne.2] at ht; simp at ht
          rcases htu with hti | htj
          · rw [hti] at ht; exact Finset.mem_biUnion.mpr ⟨i, by simp, ht⟩
          · rw [htj] at ht; exact Finset.mem_biUnion.mpr ⟨j, by simp [hpi], ht⟩
        exact ⟨fun _ => hmem ω hwi hwj, fun _ => hmem γ hgi hgj⟩
      · have hnot : ∀ (u : WNUPart k n), (u.part i).card = 1 → (u.part j).card = k - 1 →
            x ∉ (u.minor π).part b := fun u hui huj hx => by
          obtain ⟨t, ht1, ht2⟩ := Finset.mem_biUnion.mp hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1
          have hti : t ≠ i := fun h => hb (ht1.symm.trans (congrArg π h))
          have htj : t ≠ j := fun h => hb (ht1.symm.trans ((congrArg π h).trans hpi.symm))
          rw [u.other_empty hk hij hui huj hti htj] at ht2; simp at ht2
        exact ⟨fun h => (hnot γ hgi hgj h).elim, fun h => (hnot ω hwi hwj h).elim⟩
    · refine .inr ⟨π i, π j, hpi, ?_, ?_, ?_, ?_⟩
      all_goals
        rw [WNUPart.card_minor]
        have hsumU : ∀ (u : WNUPart k n) (a : Fin n),
            (u.part i).card = 1 → (u.part j).card = k - 1 → (a = i ∨ a = j) →
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => π t = π a), (u.part t).card =
              (u.part a).card := fun u a hui huj ha => by
          rw [Finset.sum_eq_single a]
          · intro t ht hta
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hti : t ≠ i := by
              intro h; subst h
              rcases ha with rfl | rfl
              · exact hta rfl
              · exact hpi ht
            have htj : t ≠ j := by
              intro h; subst h
              rcases ha with rfl | rfl
              · exact hpi ht.symm
              · exact hta rfl
            rw [u.other_empty hk hij hui huj hti htj]; simp
          · intro hna; simp at hna
      · rw [hsumU γ i hgi hgj (.inl rfl), hgi]
      · rw [hsumU ω i hwi hwj (.inl rfl), hwi]
      · rw [hsumU γ j hgi hgj (.inr rfl), hgj]
      · rw [hsumU ω j hwi hwj (.inr rfl), hwj]

/-- The repaired WNU quotient minion `overline{W}_k = W_k / ≈_k` for `k ≥ 2`. -/
@[expose] def wnuMinion (k : ℕ) (hk : 2 ≤ k) : Minion where
  Elem n := Quotient (wnuSetoid k hk n)
  minor q π := Quotient.liftOn q (fun ω => Quotient.mk _ (ω.minor π))
    (fun _ _ h => Quotient.sound (h.minor hk π))
  minor_id q := Quotient.inductionOn q fun ω => congrArg (Quotient.mk _)
    ((wnuRawMinion k).minor_id ω)
  minor_comp q π₁ π₂ := Quotient.inductionOn q fun ω => congrArg (Quotient.mk _)
    ((wnuRawMinion k).minor_comp ω π₁ π₂)

/-- Canonical `k`-ary WNU generator `({0}, {1}, ..., {k-1})` of `W_k(k)`. -/
def wnuGen (k : ℕ) (hk : 2 ≤ k) : WNUPart k ⟨k, by omega⟩ :=
  WNUPart.ofFun id

/-- The canonical generator is a `k`-ary WNU element in `overline{W}_k`. -/
theorem isWNU_wnuGen (k : ℕ) (hk : 2 ≤ k) :
    (wnuMinion k hk).IsWNU (Quotient.mk (wnuSetoid k hk ⟨k, by omega⟩) (wnuGen k hk)) := by
  intro i j
  change Quotient.mk _ ((wnuGen k hk).minor (wnuMap i)) =
    Quotient.mk _ ((wnuGen k hk).minor (wnuMap j))
  apply Quotient.sound
  have hmin : ∀ (a : Fin (⟨k, by omega⟩ : ℕ+)),
      (wnuGen k hk).minor (wnuMap a) = WNUPart.ofFun (wnuMap a) := fun a =>
    WNUPart.ofFun_minor (k := k) (n := ⟨k, by omega⟩) (m := 2) id (wnuMap a)
  have hpart : ∀ (a : Fin (⟨k, by omega⟩ : ℕ+)) (x : Fin k) (b : Fin (2 : ℕ+)),
      x ∈ ((wnuGen k hk).minor (wnuMap a)).part b ↔ wnuMap a x = b := fun a x b =>
    (congrArg (fun ω => x ∈ ω.part b) (hmin a)).to_iff.trans
      ((WNUPart.mem_part_iff _ x b).trans
        (congrArg (· = b) (WNUPart.indexOf_ofFun (wnuMap a) x)).to_iff)
  refine .inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, ?_, ?_, ?_, ?_⟩
  · let i' : Fin k := ⟨i.val, i.isLt⟩
    have hf : ((wnuGen k hk).minor (wnuMap i)).part ⟨0, by decide⟩ = {i'} :=
      Finset.ext fun x => (hpart i x ⟨0, by decide⟩).trans (by
        rw [Finset.mem_singleton]
        exact (wnuMap_eq_zero_iff (n := ⟨k, by omega⟩) i x).trans
          ⟨fun h => Fin.ext (congrArg Fin.val h), fun h => Fin.ext (congrArg Fin.val h)⟩)
    exact (congrArg Finset.card hf).trans (Finset.card_singleton _)
  · let j' : Fin k := ⟨j.val, j.isLt⟩
    have hf : ((wnuGen k hk).minor (wnuMap j)).part ⟨0, by decide⟩ = {j'} :=
      Finset.ext fun x => (hpart j x ⟨0, by decide⟩).trans (by
        rw [Finset.mem_singleton]
        exact (wnuMap_eq_zero_iff (n := ⟨k, by omega⟩) j x).trans
          ⟨fun h => Fin.ext (congrArg Fin.val h), fun h => Fin.ext (congrArg Fin.val h)⟩)
    exact (congrArg Finset.card hf).trans (Finset.card_singleton _)
  · let i' : Fin k := ⟨i.val, i.isLt⟩
    have hf : ((wnuGen k hk).minor (wnuMap i)).part ⟨1, by decide⟩ = Finset.univ.erase i' :=
      Finset.ext fun x => (hpart i x ⟨1, by decide⟩).trans (by
        rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
        exact (wnuMap_eq_one_iff (n := ⟨k, by omega⟩) i x).trans
          ⟨fun h heq => h (Fin.ext (congrArg Fin.val heq)),
            fun h heq => h (Fin.ext (congrArg Fin.val heq))⟩)
    exact (congrArg Finset.card hf).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_univ, Fintype.card_fin])
  · let j' : Fin k := ⟨j.val, j.isLt⟩
    have hf : ((wnuGen k hk).minor (wnuMap j)).part ⟨1, by decide⟩ = Finset.univ.erase j' :=
      Finset.ext fun x => (hpart j x ⟨1, by decide⟩).trans (by
        rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
        exact (wnuMap_eq_one_iff (n := ⟨k, by omega⟩) j x).trans
          ⟨fun h heq => h (Fin.ext (congrArg Fin.val heq)),
            fun h heq => h (Fin.ext (congrArg Fin.val heq))⟩)
    exact (congrArg Finset.card hf).trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j'), Finset.card_univ, Fintype.card_fin])

/-- **Lemma `le:wnu`** (repaired, `main.tex:2862-2874`): For every `k ≥ 2`, a minion `M` contains a
`k`-ary WNU element if and only if `overline{W}_k → M`. -/
theorem hasMinionHom_wnuMinion_iff (M : Minion) (k : ℕ) (hk : 2 ≤ k) :
    HasMinionHom (wnuMinion k hk) M ↔ ∃ f : M.Elem ⟨k, by omega⟩, M.IsWNU f := by
  constructor
  · rintro ⟨α⟩
    exact ⟨α.toFun (Quotient.mk _ (wnuGen k hk)), α.map_isWNU (isWNU_wnuGen k hk)⟩
  · rintro ⟨f, hf⟩
    let piOf {n : ℕ+} (ω : WNUPart k n) : Fin (⟨k, by omega⟩ : ℕ+) → Fin n := ω.indexOf
    refine ⟨⟨fun {n} q => Quotient.liftOn q (fun ω => M.minor f (piOf ω)) ?_, ?_⟩⟩
    · intro γ ω hrel
      rcases hrel with rfl | ⟨i, j, hij, hgi, hwi, hgj, hwj⟩
      · rfl
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hgi
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hwi
        let τ : Fin (2 : ℕ+) → Fin n := fun t => if t = ⟨0, by decide⟩ then i else j
        have hcomp : ∀ (u : WNUPart k n) (c : Fin (⟨k, by omega⟩ : ℕ+)),
            u.part i = {c} → (u.part j).card = k - 1 →
            piOf u = τ ∘ wnuMap (n := ⟨k, by omega⟩) c := fun u c hci huj => by
          funext x
          dsimp only [piOf, Function.comp_apply, τ]
          by_cases hxc : x = c
          · subst hxc
            have hmem : x ∈ u.part i := by rw [hci]; simp
            have hidx : u.indexOf x = i := (u.mem_part_iff x i).mp hmem
            change u.indexOf x = τ (wnuMap x x)
            rw [hidx]
            exact (by simp [τ] : i = τ ⟨0, by decide⟩).trans
              (congrArg τ (wnuMap_self (n := ⟨k, by omega⟩) x).symm)
          · have hnoti : x ∉ u.part i := by rw [hci]; simp [hxc]
            obtain ⟨t, ht⟩ := u.cover x
            have hti : t ≠ i := fun h => hnoti (h ▸ ht)
            have htj : t = j := by
              by_contra hne
              rw [u.other_empty hk hij (by rw [hci, Finset.card_singleton]) huj hti hne] at ht
              simp at ht
            rw [htj] at ht
            have hidx : u.indexOf x = j := (u.mem_part_iff x j).mp ht
            change u.indexOf x = τ (wnuMap c x)
            rw [hidx]
            exact (by simp [τ] : j = τ ⟨1, by decide⟩).trans
              (congrArg τ (wnuMap_of_ne (n := ⟨k, by omega⟩) hxc).symm)
        rw [hcomp γ a ha hgj, hcomp ω b hb hwj, M.minor_comp f τ (wnuMap a),
          M.minor_comp f τ (wnuMap b), hf a b]
    · intro n m q π
      refine Quotient.inductionOn q fun ω => ?_
      change M.minor f (piOf (ω.minor π)) = M.minor (M.minor f (piOf ω)) π
      rw [← M.minor_comp f π (piOf ω)]
      congr 1; funext x
      exact ω.indexOf_minor π x

/-- The disjoint union minion `overline{W} = ⨆_{k ≥ 3} overline{W}_k` (`main.tex:2877-2878`). -/
@[expose] def allWnuMinion : Minion :=
  Minion.disjointUnion fun q : WNUIdx => wnuMinion q.val (by have := q.prop; omega)

/-- **Corollary `le:minion_all_wnus`** (`main.tex:2880-2883`): A minion `M` contains a WNU element
of every arity `k ≥ 3` if and only if `overline{W} → M`. -/
theorem hasMinionHom_allWnuMinion_iff (M : Minion) :
    HasMinionHom allWnuMinion M ↔
      ∀ (k : ℕ) (hk : 3 ≤ k), ∃ f : M.Elem ⟨k, by omega⟩, M.IsWNU f := by
  rw [allWnuMinion, Minion.hasMinionHom_disjointUnion_iff]
  constructor
  · intro h k hk
    exact (hasMinionHom_wnuMinion_iff M k (by omega)).mp (h ⟨k, hk⟩)
  · intro h q
    exact (hasMinionHom_wnuMinion_iff M q.val (by have := q.prop; omega)).mpr (h q.val q.prop)

/-! ### Block Cardinalities, Finite Description `D = {D_0, D_1, D_*}`, and Interpretations -/

/-- Well-defined cardinality of the `i`-th block on `overline{W}_k(n)`. -/
@[expose] def wnuCard {k : ℕ} (hk : 2 ≤ k) {n : ℕ+}
    (q : (wnuMinion k hk).Elem n) (i : Fin n) : ℕ :=
  Quotient.liftOn q (fun ω => (ω.part i).card) (fun _ _ h => h.card_eq hk i)

/-- Well-defined cardinality of the `i`-th block on `overline{W}(n)`. -/
@[expose] def allWnuCard {n : ℕ+} (x : allWnuMinion.Elem n) (i : Fin n) : ℕ :=
  wnuCard (by have := x.1.prop; omega) x.2 i

/-- Sum of block cardinalities of `x ∈ overline{W}(n)` equals `x.1.val`. -/
theorem allWnuCard_sum {n : ℕ+} (x : allWnuMinion.Elem n) :
    ∑ i : Fin n, allWnuCard x i = x.1.val := by
  rcases x with ⟨q, e⟩
  refine Quotient.inductionOn e fun ω => ω.sum_card

/-- Block cardinalities add across preimages under minoring. -/
theorem allWnuCard_minor {n m : ℕ+} (x : allWnuMinion.Elem n)
    (π : Fin n → Fin m) (j : Fin m) :
    allWnuCard (allWnuMinion.minor x π) j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => π i = j), allWnuCard x i := by
  rcases x with ⟨q, e⟩
  refine Quotient.inductionOn e fun ω => ω.card_minor π j

/-- Helper lifting a `Fin q → Fin n` labeling into `allWnuMinion`. -/
@[expose] def mkAllWnu (q : WNUIdx) {n : ℕ+} (f : Fin q.val → Fin n) : allWnuMinion.Elem n :=
  ⟨q, Quotient.mk (wnuSetoid q.val (by have := q.prop; omega) n) (WNUPart.ofFun f)⟩

/-- Minoring on `mkAllWnu` composes the underlying labeling. -/
theorem mkAllWnu_minor (q : WNUIdx) {n m : ℕ+}
    (f : Fin q.val → Fin n) (π : Fin n → Fin m) :
    allWnuMinion.minor (mkAllWnu q f) π = mkAllWnu q (π ∘ f) :=
  Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) (WNUPart.ofFun_minor f π)))

/-- Well-defined binary property `D_*` on `overline{W}_k(2)` (`k ≥ 3`): both blocks have size `≥ 2`
and element `0` lies in block `0`. -/
@[expose] def wnuIsDStar {k : ℕ} (hk : 3 ≤ k)
    (e : (wnuMinion k (by omega)).Elem 2) : Prop :=
  Quotient.liftOn e
    (fun ω => 2 ≤ (ω.part ⟨0, by decide⟩).card ∧ 2 ≤ (ω.part ⟨1, by decide⟩).card ∧
      ⟨0, by omega⟩ ∈ ω.part ⟨0, by decide⟩)
    (fun γ ω h => by
      apply propext
      rcases h with rfl | ⟨i, j, _, hgi, hwi, _, _⟩
      · rfl
      · constructor
        · rintro ⟨h0, h1, _⟩; fin_cases i <;> simp_all
        · rintro ⟨h0, h1, _⟩; fin_cases i <;> simp_all)

/-- The property `D_*` lifted to `overline{W}(2)`. -/
@[expose] def allWnuIsDStar (x : allWnuMinion.Elem 2) : Prop :=
  wnuIsDStar x.1.prop x.2

/-- Properties constituting the finite rank-`2` description `D = {D_0, D_1, D_*}` on `overline{W}`
(`main.tex:2950-2963`). -/
@[expose] def wnuDescProp : Fin 3 → MinionProp allWnuMinion
  | ⟨0, _⟩ => ⟨2, { x : allWnuMinion.Elem 2 | allWnuCard x ⟨0, by decide⟩ = 0 }⟩
  | ⟨1, _⟩ => ⟨2, { x : allWnuMinion.Elem 2 | allWnuCard x ⟨0, by decide⟩ = 1 }⟩
  | ⟨2, _⟩ => ⟨2, { x : allWnuMinion.Elem 2 | allWnuIsDStar x }⟩

/-- The finite rank-`2` description `D = {D_0, D_1, D_*}` on `overline{W}`
(`main.tex:2950-2963`). -/
@[expose] def wnuDesc : Description allWnuMinion where
  Idx := Fin 3
  prop := wnuDescProp

/-- `wnuDesc` is finite. -/
theorem wnuDesc_isFinite : wnuDesc.IsFinite := by
  change Finite (Fin 3)
  infer_instance

/-- Every property in `wnuDesc` has arity `≤ 3` (in fact `= 2`). -/
theorem wnuDesc_ar_le_three (k : wnuDesc.Idx) : (wnuDesc.prop k).ar ≤ 3 := by
  change (wnuDescProp k).ar ≤ 3
  rcases k with ⟨k, hk⟩
  interval_cases k <;> decide +revert

/-- `descEquiv wnuDesc` preserves zero block cardinality. -/
theorem descEquiv_wnu_card_zero {n : ℕ+} {x y : allWnuMinion.Elem n}
    (h : descEquiv wnuDesc x y) (i : Fin n) :
    allWnuCard x i = 0 ↔ allWnuCard y i = 0 := by
  let π : Fin n → Fin (2 : ℕ+) := fun j => if j = i then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have h0 := h (⟨0, by decide⟩ : Fin 3) π
  change allWnuCard (allWnuMinion.minor x π) ⟨0, by decide⟩ = 0 ↔
    allWnuCard (allWnuMinion.minor y π) ⟨0, by decide⟩ = 0 at h0
  have hf : Finset.univ.filter (fun j : Fin n => π j = ⟨0, by decide⟩) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs with hji
    · simp [hji]
    · exact ⟨fun hc => (by decide : ¬ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) hc |>.elim,
        fun heq => (hji heq).elim⟩
  simpa only [allWnuCard_minor, hf, Finset.sum_singleton] using h0

/-- `descEquiv wnuDesc` preserves unit block cardinality. -/
theorem descEquiv_wnu_card_one {n : ℕ+} {x y : allWnuMinion.Elem n}
    (h : descEquiv wnuDesc x y) (i : Fin n) :
    allWnuCard x i = 1 ↔ allWnuCard y i = 1 := by
  let π : Fin n → Fin (2 : ℕ+) := fun j => if j = i then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have h1 := h (⟨1, by decide⟩ : Fin 3) π
  change allWnuCard (allWnuMinion.minor x π) ⟨0, by decide⟩ = 1 ↔
    allWnuCard (allWnuMinion.minor y π) ⟨0, by decide⟩ = 1 at h1
  have hf : Finset.univ.filter (fun j : Fin n => π j = ⟨0, by decide⟩) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs with hji
    · simp [hji]
    · exact ⟨fun hc => (by decide : ¬ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) hc |>.elim,
        fun heq => (hji heq).elim⟩
  simpa only [allWnuCard_minor, hf, Finset.sum_singleton] using h1

/-- `descEquiv wnuDesc` preserves `D_*`. -/
theorem descEquiv_wnu_dstar {x y : allWnuMinion.Elem 2}
    (h : descEquiv wnuDesc x y) : allWnuIsDStar x ↔ allWnuIsDStar y := by
  have h2 := h (⟨2, by decide⟩ : Fin 3) id
  change allWnuIsDStar (allWnuMinion.minor x id) ↔ allWnuIsDStar (allWnuMinion.minor y id) at h2
  rwa [allWnuMinion.minor_id, allWnuMinion.minor_id] at h2

/-- `descEquiv wnuDesc` preserves `C_*`. -/
theorem descEquiv_wnu_cstar {x y : allWnuMinion.Elem 2}
    (h : descEquiv wnuDesc x y) :
    allWnuIsDStar (allWnuMinion.minor x (fun t => if t = ⟨0, by decide⟩ then ⟨1, by decide⟩
      else ⟨0, by decide⟩)) ↔
    allWnuIsDStar (allWnuMinion.minor y (fun t => if t = ⟨0, by decide⟩ then ⟨1, by decide⟩
      else ⟨0, by decide⟩)) :=
  h (⟨2, by decide⟩ : Fin 3) (fun t => if t =
    ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩)

/-- Projection maps `(1, 2, 3, 3)` and `(1, 2, i, 3)` for `E_i^I` over `overline{W}`. -/
@[expose] def wnuEProj (idx : Fin 2) : Fin 2 → (Fin (4 : ℕ+) → Fin (3 : ℕ+))
  | ⟨0, _⟩ => fun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨2, by decide⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => fun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨idx.val, by have := idx.isLt; change idx.val < 3; omega⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩

/-- The `Σ_Γ`-interpretation `I` of the 2D grid over `overline{W}` (`main.tex:2893-2909`). -/
@[expose] def wnuGridInterp : Interpretation gridSig allWnuMinion where
  dom := ⟨3, Set.univ⟩
  rel
    | .O => ⟨3, { x : allWnuMinion.Elem 3 |
        allWnuCard x ⟨0, by decide⟩ = 0 ∧ allWnuCard x ⟨1, by decide⟩ = 0 }⟩
    | .E1 => ⟨4, { x : allWnuMinion.Elem 4 | allWnuCard x ⟨2, by decide⟩ = 1 }⟩
    | .E2 => ⟨4, { x : allWnuMinion.Elem 4 | allWnuCard x ⟨2, by decide⟩ = 1 }⟩
  proj
    | .O, _ => id
    | .E1, j => wnuEProj ⟨0, by decide⟩ j
    | .E2, j => wnuEProj ⟨1, by decide⟩ j

theorem wnuGridInterp_rel_E1 :
    wnuGridInterp.rel .E1 =
      ⟨4, { x : allWnuMinion.Elem 4 | allWnuCard x ⟨2, by decide⟩ = 1 }⟩ := rfl

theorem wnuGridInterp_rel_E2 :
    wnuGridInterp.rel .E2 =
      ⟨4, { x : allWnuMinion.Elem 4 | allWnuCard x ⟨2, by decide⟩ = 1 }⟩ := rfl

/-- The `Σ_∇`-interpretation `I` of triangular slices over `overline{W}`
(`main.tex:3097-3106`). -/
@[expose] def wnuTriInterp : Interpretation triangleSig allWnuMinion where
  dom := ⟨3, Set.univ⟩
  rel
    | .O => ⟨3, { x : allWnuMinion.Elem 3 |
        allWnuCard x ⟨0, by decide⟩ = 0 ∧ allWnuCard x ⟨1, by decide⟩ = 0 }⟩
    | .W => ⟨3, { x : allWnuMinion.Elem 3 | allWnuCard x ⟨2, by decide⟩ = 0 }⟩
    | .E1 => ⟨4, { x : allWnuMinion.Elem 4 | allWnuCard x ⟨2, by decide⟩ = 1 }⟩
    | .E2 => ⟨4, { x : allWnuMinion.Elem 4 | allWnuCard x ⟨2, by decide⟩ = 1 }⟩
  proj
    | .O, _ => id
    | .W, _ => id
    | .E1, j => wnuEProj ⟨0, by decide⟩ j
    | .E2, j => wnuEProj ⟨1, by decide⟩ j

theorem wnuTriInterp_rel_W :
    wnuTriInterp.rel .W =
      ⟨3, { x : allWnuMinion.Elem 3 | allWnuCard x ⟨2, by decide⟩ = 0 }⟩ := rfl

private theorem wnuTriInterp_restrict_rel (q : WNUIdx) (R : triangleSig.Sym) :
    (wnuTriInterp.restrictSummand q).rel R =
      ⟨(wnuTriInterp.rel R).ar,
        {g | (⟨q, g⟩ : allWnuMinion.Elem (wnuTriInterp.rel R).ar) ∈
          (wnuTriInterp.rel R).pred}⟩ := rfl

private theorem wnuTriInterp_restrict_proj (q : WNUIdx) (R : triangleSig.Sym)
    (i : Fin (triangleSig.ar R)) :
    (wnuTriInterp.restrictSummand q).proj R i = wnuTriInterp.proj R i := rfl

/-- Claim 1 (both §6.6.1 and §6.6.2): For every `k ≥ 3`, the restricted interpretation
`S_{I_k}` over `overline{W}_k` is homomorphically equivalent to `∇_{k+2}`. -/
theorem wnuTriInterp_summand_homEquiv (q : WNUIdx) :
    HasHom (globalStruct (wnuTriInterp.restrictSummand q))
      (triangleStruct ⟨q.val + 2, by omega⟩) ∧
    HasHom (triangleStruct ⟨q.val + 2, by omega⟩)
      (globalStruct (wnuTriInterp.restrictSummand q)) := by
  have hk2 : 2 ≤ q.val := by have := q.prop; omega
  have hcardSum : ∀ (x : (wnuMinion q.val hk2).Elem 3),
      wnuCard hk2 x ⟨0, by decide⟩ + wnuCard hk2 x ⟨1, by decide⟩ +
        wnuCard hk2 x ⟨2, by decide⟩ = q.val := fun x => by
    have h := allWnuCard_sum (⟨q, x⟩ : allWnuMinion.Elem 3)
    rw [wnuSumFin3] at h
    exact h
  have hcardMinor : ∀ (e : (wnuMinion q.val hk2).Elem 4) (π : Fin (4 : ℕ+) → Fin (3 : ℕ+))
      (j : Fin (3 : ℕ+)), wnuCard hk2 ((wnuMinion q.val hk2).minor e π) j =
        ∑ i : Fin (4 : ℕ+), if π i = j then wnuCard hk2 e i else 0 := fun e π j => by
    have h := allWnuCard_minor (⟨q, e⟩ : allWnuMinion.Elem 4) π j
    rw [Finset.sum_filter] at h
    exact h
  constructor
  · refine ⟨⟨fun u =>
        ⟨⟨⟨wnuCard (n := 3) hk2 u.1 ⟨0, by decide⟩ + 1, Nat.succ_pos _⟩,
          ⟨wnuCard (n := 3) hk2 u.1 ⟨1, by decide⟩ + 1, Nat.succ_pos _⟩⟩,
          by
            have := hcardSum u.1
            change (wnuCard (n := 3) hk2 u.1 ⟨0, by decide⟩ + 1) +
              (wnuCard (n := 3) hk2 u.1 ⟨1, by decide⟩ + 1) ≤ q.val + 2
            omega⟩, ?_⟩⟩
    intro R t ht
    obtain ⟨w, hw, hproj⟩ := ht
    dsimp only [wnuTriInterp_restrict_rel, wnuTriInterp_restrict_proj] at w hw hproj
    cases R with
    | O =>
      dsimp only [wnuTriInterp] at w hw hproj
      have h0 : (t 0).1 = (wnuMinion q.val hk2).minor w id := hproj 0
      rw [(wnuMinion q.val hk2).minor_id] at h0
      have hw0 : wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ = 0 ∧
          wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ = 0 := by
        dsimp only [allWnuCard] at hw
        rw [h0]; exact hw
      change GridPt.mk ⟨wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1, _⟩ = ⟨1, 1⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by change wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1 = 1; omega))
        (PNat.eq (by change wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1 = 1; omega))
    | W =>
      dsimp only [wnuTriInterp] at w hw hproj
      have h0 : (t 0).1 = (wnuMinion q.val hk2).minor w id := hproj 0
      rw [(wnuMinion q.val hk2).minor_id] at h0
      have hw2 : wnuCard (n := 3) hk2 (t 0).1 ⟨2, by decide⟩ = 0 := by
        dsimp only [allWnuCard] at hw
        rw [h0]; exact hw
      have hs := hcardSum (t 0).1
      change (wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1) +
        (wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1) = q.val + 2
      omega
    | E1 =>
      dsimp only [wnuTriInterp] at w hw hproj
      have hw1 : wnuCard (n := 4) hk2 w ⟨2, by decide⟩ = 1 := hw
      have ht0 : (t 0).1 = (wnuMinion q.val hk2).minor w
          (wnuEProj ⟨0, by decide⟩ ⟨0, by decide⟩) := hproj ⟨0, by decide⟩
      have ht1 : (t 1).1 = (wnuMinion q.val hk2).minor w
          (wnuEProj ⟨0, by decide⟩ ⟨1, by decide⟩) := hproj ⟨1, by decide⟩
      have hx0 : wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨0, by decide⟩ := by
        rw [ht0, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      have hy0 : wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨1, by decide⟩ := by
        rw [ht0, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      have hx1 : wnuCard (n := 3) hk2 (t 1).1 ⟨0, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨0, by decide⟩ + wnuCard (n := 4) hk2 w ⟨2, by decide⟩ := by
        rw [ht1, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      have hy1 : wnuCard (n := 3) hk2 (t 1).1 ⟨1, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨1, by decide⟩ := by
        rw [ht1, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      change GridPt.mk ⟨wnuCard (n := 3) hk2 (t 1).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨wnuCard (n := 3) hk2 (t 1).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1, _⟩ + 1,
         ⟨wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1, _⟩⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change wnuCard (n := 3) hk2 (t 1).1 ⟨0, by decide⟩ + 1 =
            (wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1) + 1
          omega))
        (PNat.eq (by
          change wnuCard (n := 3) hk2 (t 1).1 ⟨1, by decide⟩ + 1 =
            wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1
          omega))
    | E2 =>
      dsimp only [wnuTriInterp] at w hw hproj
      have hw1 : wnuCard (n := 4) hk2 w ⟨2, by decide⟩ = 1 := hw
      have ht0 : (t 0).1 = (wnuMinion q.val hk2).minor w
          (wnuEProj ⟨1, by decide⟩ ⟨0, by decide⟩) := hproj ⟨0, by decide⟩
      have ht1 : (t 1).1 = (wnuMinion q.val hk2).minor w
          (wnuEProj ⟨1, by decide⟩ ⟨1, by decide⟩) := hproj ⟨1, by decide⟩
      have hx0 : wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨0, by decide⟩ := by
        rw [ht0, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      have hy0 : wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨1, by decide⟩ := by
        rw [ht0, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      have hx1 : wnuCard (n := 3) hk2 (t 1).1 ⟨0, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨0, by decide⟩ := by
        rw [ht1, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      have hy1 : wnuCard (n := 3) hk2 (t 1).1 ⟨1, by decide⟩ =
          wnuCard (n := 4) hk2 w ⟨1, by decide⟩ + wnuCard (n := 4) hk2 w ⟨2, by decide⟩ := by
        rw [ht1, hcardMinor, wnuSumFin4]; simp [wnuEProj]
      change GridPt.mk ⟨wnuCard (n := 3) hk2 (t 1).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨wnuCard (n := 3) hk2 (t 1).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1, _⟩,
         ⟨wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1, _⟩ + 1⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change wnuCard (n := 3) hk2 (t 1).1 ⟨0, by decide⟩ + 1 =
            wnuCard (n := 3) hk2 (t 0).1 ⟨0, by decide⟩ + 1
          omega))
        (PNat.eq (by
          change wnuCard (n := 3) hk2 (t 1).1 ⟨1, by decide⟩ + 1 =
            (wnuCard (n := 3) hk2 (t 0).1 ⟨1, by decide⟩ + 1) + 1
          omega))
  · let mk3 (m n : ℕ) : (wnuMinion q.val hk2).Elem 3 :=
      Quotient.mk (wnuSetoid q.val hk2 3) (WNUPart.ofFun fun z : Fin q.val =>
        if z.val < m - 1 then ⟨0, by decide⟩
        else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
        else ⟨2, by decide⟩)
    refine ⟨⟨fun u => ⟨mk3 u.1.fst.val u.1.snd.val, trivial⟩, ?_⟩⟩
    intro R t ht
    change ∃ w : (wnuMinion q.val hk2).Elem (wnuTriInterp.rel R).ar,
      (⟨q, w⟩ : allWnuMinion.Elem (wnuTriInterp.rel R).ar) ∈ (wnuTriInterp.rel R).pred ∧
      ∀ j : Fin (triangleSig.ar R),
        mk3 (t j).1.fst.val (t j).1.snd.val =
          (wnuMinion q.val hk2).minor w (wnuTriInterp.proj R j)
    cases R with
    | O =>
      have h0 : (t 0).1 = ⟨1, 1⟩ := ht
      refine ⟨mk3 1 1, ?_, fun j => ?_⟩
      · change wnuCard hk2 (mk3 1 1) ⟨0, by decide⟩ = 0 ∧
          wnuCard hk2 (mk3 1 1) ⟨1, by decide⟩ = 0
        have hlt : ∀ z : Fin q.val, ¬ (z.val < 0) := fun _ => Nat.not_lt_zero _
        have hge : ∀ z : Fin q.val, ¬ (q.val ≤ z.val) := fun z => not_le.mpr z.isLt
        constructor <;>
          (change (Finset.univ.filter _).card = 0
           rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
           intro z _; simp [hlt z, hge z])
      · fin_cases j
        symm
        change (wnuMinion q.val hk2).minor (mk3 1 1) id = mk3 (t 0).1.fst.val (t 0).1.snd.val
        rw [(wnuMinion q.val hk2).minor_id, h0]; rfl
    | W =>
      have hW : (t 0).1.fst.val + (t 0).1.snd.val = q.val + 2 := ht
      refine ⟨mk3 (t 0).1.fst.val (t 0).1.snd.val, ?_, fun j => ?_⟩
      · dsimp only [wnuTriInterp, allWnuCard, wnuCard, mk3]
        change (Finset.univ.filter _).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _
        have h1 := (t 0).1.fst.pos; have h2 := (t 0).1.snd.pos
        by_cases hz : z.val < (t 0).1.fst.val - 1
        · simp [hz]
        · have hge : q.val - ((t 0).1.snd.val - 1) ≤ z.val := by omega
          simp [hz, hge]
      · fin_cases j
        exact ((wnuMinion q.val hk2).minor_id _).symm
    | E1 =>
      have hE : (t 1).1 = ⟨(t 0).1.fst + 1, (t 0).1.snd⟩ := ht
      set m := (t 0).1.fst.val; set n := (t 0).1.snd.val
      have hm1 : 1 ≤ m := (t 0).1.fst.pos; have hn1 : 1 ≤ n := (t 0).1.snd.pos
      have hsum : m + 1 + n ≤ q.val + 2 := by have := (t 1).2; rw [hE] at this; exact this
      let w : (wnuMinion q.val hk2).Elem 4 :=
        Quotient.mk (wnuSetoid q.val hk2 4) (WNUPart.ofFun fun z : Fin q.val =>
          if z.val < m - 1 then ⟨0, by decide⟩
          else if z.val = m - 1 then ⟨2, by decide⟩
          else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
          else ⟨3, by decide⟩)
      refine ⟨w, ?_, fun j => ?_⟩
      · dsimp only [wnuTriInterp, allWnuCard, wnuCard, w]
        change (Finset.univ.filter _).card = 1
        have hfilt : Finset.univ.filter (fun z : Fin q.val =>
            (if z.val < m - 1 then (⟨0, by decide⟩ : Fin (4 : ℕ+))
             else if z.val = m - 1 then ⟨2, by decide⟩
             else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
             else ⟨3, by decide⟩) = ⟨2, by decide⟩) = {⟨m - 1, by omega⟩} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hz
            split_ifs at hz with h1 h2 h3
            · exact (by decide : ¬ (⟨0, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · exact Fin.ext h2
            · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · exact (by decide : ¬ (⟨3, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
          · rintro rfl; simp
        rw [hfilt, Finset.card_singleton]
      · fin_cases j
        · change mk3 m n = Quotient.mk _ ((WNUPart.ofFun _).minor _)
          exact ((congrArg (Quotient.mk _) (WNUPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg WNUPart.ofFun (funext fun z => by
              dsimp only [wnuTriInterp, Function.comp_apply, wnuEProj]
              split_ifs <;> first | rfl | (exfalso; omega))))).symm
        · have hf1 : (t 1).1.fst.val = m + 1 := by rw [hE]; rfl
          have hs1 : (t 1).1.snd.val = n := by rw [hE]
          change mk3 (t 1).1.fst.val (t 1).1.snd.val = Quotient.mk _ ((WNUPart.ofFun _).minor _)
          rw [hf1, hs1]
          exact ((congrArg (Quotient.mk _) (WNUPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg WNUPart.ofFun (funext fun z => by
              dsimp only [wnuTriInterp, Function.comp_apply, wnuEProj]
              split_ifs <;> first | rfl | (exfalso; omega))))).symm
    | E2 =>
      have hE : (t 1).1 = ⟨(t 0).1.fst, (t 0).1.snd + 1⟩ := ht
      set m := (t 0).1.fst.val; set n := (t 0).1.snd.val
      have hm1 : 1 ≤ m := (t 0).1.fst.pos; have hn1 : 1 ≤ n := (t 0).1.snd.pos
      have hsum : m + (n + 1) ≤ q.val + 2 := by have := (t 1).2; rw [hE] at this; exact this
      let w : (wnuMinion q.val hk2).Elem 4 :=
        Quotient.mk (wnuSetoid q.val hk2 4) (WNUPart.ofFun fun z : Fin q.val =>
          if z.val < m - 1 then ⟨0, by decide⟩
          else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
          else if z.val = q.val - n then ⟨2, by decide⟩
          else ⟨3, by decide⟩)
      refine ⟨w, ?_, fun j => ?_⟩
      · dsimp only [wnuTriInterp, allWnuCard, wnuCard, w]
        change (Finset.univ.filter _).card = 1
        have hfilt : Finset.univ.filter (fun z : Fin q.val =>
            (if z.val < m - 1 then (⟨0, by decide⟩ : Fin (4 : ℕ+))
             else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
             else if z.val = q.val - n then ⟨2, by decide⟩
             else ⟨3, by decide⟩) = ⟨2, by decide⟩) = {⟨q.val - n, by omega⟩} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hz
            split_ifs at hz with h1 h2 h3
            · exact (by decide : ¬ (⟨0, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · exact Fin.ext h3
            · exact (by decide : ¬ (⟨3, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
          · rintro rfl
            simp [show ¬ q.val - n < m - 1 by omega, show ¬ q.val - (n - 1) ≤ q.val - n by omega]
        rw [hfilt, Finset.card_singleton]
      · fin_cases j
        · change mk3 m n = Quotient.mk _ ((WNUPart.ofFun _).minor _)
          exact ((congrArg (Quotient.mk _) (WNUPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg WNUPart.ofFun (funext fun z => by
              dsimp only [wnuTriInterp, Function.comp_apply, wnuEProj]
              split_ifs <;> rfl)))).symm
        · have hf1 : (t 1).1.fst.val = m := by rw [hE]
          have hs1 : (t 1).1.snd.val = n + 1 := by rw [hE]; rfl
          change mk3 (t 1).1.fst.val (t 1).1.snd.val = Quotient.mk _ ((WNUPart.ofFun _).minor _)
          rw [hf1, hs1]
          exact ((congrArg (Quotient.mk _) (WNUPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg WNUPart.ofFun (funext fun z => by
              dsimp only [wnuTriInterp, Function.comp_apply, wnuEProj]
              split_ifs <;> first | rfl | (exfalso; omega))))).symm

/-- Claim 1 (§6.6.1): `globalStruct wnuGridInterp` is finitely equivalent to `gridStruct`. -/
theorem wnuGridInterp_finitelyEquivalent :
    FinitelyEquivalent (globalStruct wnuGridInterp) gridStruct := by
  intro J
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨fun v => ⟨⟨allWnuCard (F.toFun v).1 ⟨0, by decide⟩ + 1, Nat.succ_pos _⟩,
        ⟨allWnuCard (F.toFun v).1 ⟨1, by decide⟩ + 1, Nat.succ_pos _⟩⟩, ?_⟩⟩
    intro R t ht
    obtain ⟨w, hw, hproj⟩ := F.map_rel R t ht
    cases R with
    | O =>
      dsimp only [wnuGridInterp] at w hw hproj
      have h0 : (F.toFun (t 0)).1 = w := by
        have := hproj 0; rwa [allWnuMinion.minor_id] at this
      change GridPt.mk ⟨allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1, _⟩ = ⟨1, 1⟩
      rw [h0]
      exact congrArg₂ GridPt.mk
        (PNat.eq (by have := hw.1; change allWnuCard (n := 3) w ⟨0, by decide⟩ + 1 = 1; omega))
        (PNat.eq (by have := hw.2; change allWnuCard (n := 3) w ⟨1, by decide⟩ + 1 = 1; omega))
    | E1 =>
      dsimp only [wnuGridInterp] at w hw hproj
      have ht0 : (F.toFun (t 0)).1 = allWnuMinion.minor w
          (wnuEProj ⟨0, by decide⟩ ⟨0, by decide⟩) := hproj ⟨0, by decide⟩
      have ht1 : (F.toFun (t 1)).1 = allWnuMinion.minor w
          (wnuEProj ⟨0, by decide⟩ ⟨1, by decide⟩) := hproj ⟨1, by decide⟩
      have hx0 : allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ =
          allWnuCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht0, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hy0 : allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ =
          allWnuCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht0, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hx1 : allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ =
          allWnuCard (n := 4) w ⟨0, by decide⟩ + allWnuCard (n := 4) w ⟨2, by decide⟩ := by
        rw [ht1, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hy1 : allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ =
          allWnuCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht1, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hw1 : allWnuCard (n := 4) w ⟨2, by decide⟩ = 1 := hw
      change GridPt.mk ⟨allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1, _⟩ + 1,
         ⟨allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1, _⟩⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1 =
            (allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1) + 1
          omega))
        (PNat.eq (by
          change allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1 =
            allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1
          omega))
    | E2 =>
      dsimp only [wnuGridInterp] at w hw hproj
      have ht0 : (F.toFun (t 0)).1 = allWnuMinion.minor w
          (wnuEProj ⟨1, by decide⟩ ⟨0, by decide⟩) := hproj ⟨0, by decide⟩
      have ht1 : (F.toFun (t 1)).1 = allWnuMinion.minor w
          (wnuEProj ⟨1, by decide⟩ ⟨1, by decide⟩) := hproj ⟨1, by decide⟩
      have hx0 : allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ =
          allWnuCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht0, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hy0 : allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ =
          allWnuCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht0, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hx1 : allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ =
          allWnuCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht1, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hy1 : allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ =
          allWnuCard (n := 4) w ⟨1, by decide⟩ + allWnuCard (n := 4) w ⟨2, by decide⟩ := by
        rw [ht1, allWnuCard_minor, Finset.sum_filter, wnuSumFin4]; simp [wnuEProj]
      have hw1 : allWnuCard (n := 4) w ⟨2, by decide⟩ = 1 := hw
      change GridPt.mk ⟨allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1, _⟩,
         ⟨allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1, _⟩ + 1⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1 =
            allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1
          omega))
        (PNat.eq (by
          change allWnuCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1 =
            (allWnuCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1) + 1
          omega))
  · rintro ⟨H⟩
    let M := max 3 (Finset.univ.sup fun v : Fin J.size =>
      (H.toFun v).fst.val + (H.toFun v).snd.val)
    let q : WNUIdx := ⟨M, le_max_left 3 _⟩
    obtain ⟨_, ⟨G⟩⟩ := wnuTriInterp_summand_homEquiv q
    let toTri : Fin J.size → (triangleStruct ⟨M + 2, by omega⟩).Dom := fun v =>
      ⟨H.toFun v, by
        have hle : (H.toFun v).fst.val + (H.toFun v).snd.val ≤ M :=
          le_trans (Finset.le_sup (f := fun v : Fin J.size =>
            (H.toFun v).fst.val + (H.toFun v).snd.val) (Finset.mem_univ v)) (le_max_right 3 _)
        change (H.toFun v).fst.val + (H.toFun v).snd.val ≤ M + 2
        omega⟩
    refine ⟨⟨fun v => ⟨⟨q, (G.toFun (toTri v)).1⟩, trivial⟩, ?_⟩⟩
    intro R t ht
    cases R with
    | O =>
      have hO : (H.toFun (t 0)) = ⟨1, 1⟩ := H.map_rel .O t ht
      obtain ⟨w, hw, hproj⟩ := G.map_rel .O (fun i => toTri (t i)) hO
      exact ⟨⟨q, w⟩, hw, fun i => Sigma.ext rfl (heq_of_eq (hproj i))⟩
    | E1 =>
      have hE : (H.toFun (t 1)) = ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd⟩ :=
        H.map_rel .E1 t ht
      obtain ⟨w, hw, hproj⟩ := G.map_rel .E1 (fun i => toTri (t i)) hE
      exact ⟨⟨q, w⟩, hw, fun i => Sigma.ext rfl (heq_of_eq (hproj i))⟩
    | E2 =>
      have hE : (H.toFun (t 1)) = ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1⟩ :=
        H.map_rel .E2 t ht
      obtain ⟨w, hw, hproj⟩ := G.map_rel .E2 (fun i => toTri (t i)) hE
      exact ⟨⟨q, w⟩, hw, fun i => Sigma.ext rfl (heq_of_eq (hproj i))⟩

end WNUMinions

end Papers.arxiv_2504_04639

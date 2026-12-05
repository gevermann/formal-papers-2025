module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Waldemar Hołubowski, Sławomir Kusiński, "On the methods of reduction of some types of
Marczewski-Burstin measurable functions to continuous functions on products of perfect sets",
arXiv:2506.06458 (arXiv:2506.06458v2), https://arxiv.org/abs/2506.06458. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_06458.EllentuckBase

/-!
# Stem-Translation Homeomorphisms and Stem-Preserving $(r^d)$-Algebras

This module develops the product-wise stem-translation and stem-stripping maps on Ellentuck
$d$-cubes together with the stem-preserving Marczewski–Burstin algebra (`IsStemMarczewskiR`),
ideal (`IsStemMarczewskiRNull`), and measurability (`IsStemMarczewskiRMeasurable`):

1. **Stem-translation and stem-stripping** (`ellentuckStemTranslate`, `ellentuckStemStrip`):
   continuity in the Euclidean product topology, inverse identities on Ellentuck cubes, and
   preservation of Ellentuck $d$-cubes (`image_ellentuckStemTranslate_pi`,
   `image_ellentuckStemTranslate_mem_ellentuckCubes`,
   `image_ellentuckStemStrip_mem_ellentuckCubes`).
2. **Stem-preserving $(r^d)$ and $(r^d_0)$**: algebra and ideal closure lemmas for
   `IsStemMarczewskiR` and `IsStemMarczewskiRNull`, and implication to the stem-changing
   properties `IsMarczewskiR`, `IsMarczewskiRNull`, and `IsMarczewskiRMeasurable`.
3. **Low-dimensional equivalence ($d \le 1$)**: equivalence between the stem-preserving and
   stem-changing properties for $d \le 1$ (`isStemMarczewskiRNull_iff_of_le_one`,
   `isStemMarczewskiR_iff_of_le_one`, `isStemMarczewskiRMeasurable_iff_of_le_one`).

## Main declarations

- `Papers.arxiv_2506_06458.ellentuckStemTranslate`,
  `Papers.arxiv_2506_06458.ellentuckStemStrip`,
  `Papers.arxiv_2506_06458.continuous_ellentuckStemTranslate`,
  `Papers.arxiv_2506_06458.continuous_ellentuckStemStrip`
- `Papers.arxiv_2506_06458.ellentuckStemStrip_ellentuckStemTranslate_of_mem`,
  `Papers.arxiv_2506_06458.ellentuckStemTranslate_ellentuckStemStrip_of_mem`,
  `Papers.arxiv_2506_06458.image_ellentuckStemTranslate_pi_empty`,
  `Papers.arxiv_2506_06458.image_ellentuckStemTranslate_pi`,
  `Papers.arxiv_2506_06458.image_ellentuckStemTranslate_mem_ellentuckCubes`,
  `Papers.arxiv_2506_06458.image_ellentuckStemStrip_mem_ellentuckCubes`
- `Papers.arxiv_2506_06458.IsStemMarczewskiR`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiRNull`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiRMeasurable`
- `Papers.arxiv_2506_06458.IsStemMarczewskiRNull.isMarczewskiRNull`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiR.isMarczewskiR`,
  `Papers.arxiv_2506_06458.IsStemMarczewskiRMeasurable.isMarczewskiRMeasurable`
- `Papers.arxiv_2506_06458.isStemMarczewskiRNull_iff_of_le_one`,
  `Papers.arxiv_2506_06458.isStemMarczewskiR_iff_of_le_one`,
  `Papers.arxiv_2506_06458.isStemMarczewskiRMeasurable_iff_of_le_one`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 2 (L369–371): stemless reduction via `ellentuckStemTranslate` and `ellentuckStemStrip`.
- Section 3 (L614, L649): continuous reduction on Ellentuck cubes via stem translation.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Topology Descriptive
open scoped Papers.arxiv_2506_06458

section EllentuckStemTranslation

private lemma continuous_dropFinset (s : Finset ℕ) :
    Continuous (fun X : InfSubNat ↦ X.dropFinset s) := by
  rw [InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro k
  by_cases h : ∀ a ∈ s, a < k
  · have heq : (fun X : InfSubNat ↦ (X.dropFinset s).toCantor k) = fun X ↦ X.toCantor k :=
      funext fun X ↦ Bool.eq_iff_iff.mpr <| ((X.dropFinset s).toCantor_eq_true_iff k).trans <|
        InfSubNat.mem_dropFinset_iff.trans <|
          (and_iff_left h).trans (X.toCantor_eq_true_iff k).symm
    exact heq ▸ InfSubNat.continuous_toCantor_apply k
  · have heq : (fun X : InfSubNat ↦ (X.dropFinset s).toCantor k) = fun _ ↦ false :=
      funext fun X ↦ Bool.eq_false_iff.mpr fun ht ↦
        h ((InfSubNat.mem_dropFinset_iff.mp (((X.dropFinset s).toCantor_eq_true_iff k).mp ht)).2)
    exact heq ▸ continuous_const

private lemma continuous_appendFinset (s : Finset ℕ) :
    Continuous (fun X : InfSubNat ↦ InfSubNat.appendFinset s X) := by
  rw [InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro k
  by_cases hk : k ∈ s
  · have heq :
        (fun X : InfSubNat ↦ (InfSubNat.appendFinset s X).toCantor k) = fun _ ↦ true :=
      funext fun X ↦ ((InfSubNat.appendFinset s X).toCantor_eq_true_iff k).mpr
        (InfSubNat.mem_appendFinset_iff.mpr (Or.inl hk))
    exact heq ▸ continuous_const
  · have heq : (fun X : InfSubNat ↦ (InfSubNat.appendFinset s X).toCantor k) =
        fun X ↦ X.toCantor k :=
      funext fun X ↦ Bool.eq_iff_iff.mpr <|
        ((InfSubNat.appendFinset s X).toCantor_eq_true_iff k).trans <|
          InfSubNat.mem_appendFinset_iff.trans <|
            (or_iff_right hk).trans (X.toCantor_eq_true_iff k).symm
    exact heq ▸ InfSubNat.continuous_toCantor_apply k

/-- Product-wise stem-translation map $\psi_s(X)_m = s_m \cup (X_m \setminus [0, \max s_m])$
translating stemless cubes $\prod_{m < d} (\emptyset, B_m)^\omega$ onto
$\prod_{m < d} (s_m, B_m)^\omega$. -/
def ellentuckStemTranslate {d : ℕ∞} (s : CubeIdx d → Finset ℕ)
    (X : CubeIdx d → InfSubNat) : CubeIdx d → InfSubNat :=
  fun m ↦ InfSubNat.appendFinset (s m) ((X m).dropFinset (s m))

/-- Definitional unfolding of `ellentuckStemTranslate`. -/
lemma ellentuckStemTranslate_def {d : ℕ∞} (s : CubeIdx d → Finset ℕ) :
    ellentuckStemTranslate s =
      fun X m ↦ InfSubNat.appendFinset (s m) ((X m).dropFinset (s m)) := by
  rfl

/-- Coordinatewise application of `ellentuckStemTranslate`. -/
@[simp, grind =]
lemma ellentuckStemTranslate_apply {d : ℕ∞} (s : CubeIdx d → Finset ℕ)
    (X : CubeIdx d → InfSubNat) (m : CubeIdx d) :
    ellentuckStemTranslate s X m =
      InfSubNat.appendFinset (s m) ((X m).dropFinset (s m)) := by
  rfl

/-- Product-wise stem-stripping map $\psi_s^{-1}(Y)_m = Y_m \setminus [0, \max s_m]$. -/
def ellentuckStemStrip {d : ℕ∞} (s : CubeIdx d → Finset ℕ)
    (Y : CubeIdx d → InfSubNat) : CubeIdx d → InfSubNat :=
  fun m ↦ (Y m).dropFinset (s m)

/-- Definitional unfolding of `ellentuckStemStrip`. -/
lemma ellentuckStemStrip_def {d : ℕ∞} (s : CubeIdx d → Finset ℕ) :
    ellentuckStemStrip s = fun Y m ↦ (Y m).dropFinset (s m) := by
  rfl

/-- Coordinatewise application of `ellentuckStemStrip`. -/
@[simp, grind =]
lemma ellentuckStemStrip_apply {d : ℕ∞} (s : CubeIdx d → Finset ℕ)
    (Y : CubeIdx d → InfSubNat) (m : CubeIdx d) :
    ellentuckStemStrip s Y m = (Y m).dropFinset (s m) := by
  rfl

/-- `ellentuckStemTranslate s` is continuous in the Euclidean product topology. -/
theorem continuous_ellentuckStemTranslate {d : ℕ∞} (s : CubeIdx d → Finset ℕ) :
    Continuous (ellentuckStemTranslate s) :=
  continuous_pi fun m ↦ (continuous_appendFinset (s m)).comp
    ((continuous_dropFinset (s m)).comp (continuous_apply m))

/-- `ellentuckStemStrip s` is continuous in the Euclidean product topology. -/
theorem continuous_ellentuckStemStrip {d : ℕ∞} (s : CubeIdx d → Finset ℕ) :
    Continuous (ellentuckStemStrip s) :=
  continuous_pi fun m ↦ (continuous_dropFinset (s m)).comp (continuous_apply m)

private lemma dropFinset_appendFinset_self (s : Finset ℕ) (Z : InfSubNat) :
    (InfSubNat.appendFinset s (Z.dropFinset s)).dropFinset s = Z.dropFinset s :=
  SetLike.ext fun k ↦ by
    simp only [InfSubNat.mem_dropFinset_iff, InfSubNat.mem_appendFinset_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim (fun hks ↦ False.elim ((lt_irrefl k) (h2 k hks)))
      And.left, h2⟩, fun ⟨hkZ, h2⟩ ↦ ⟨Or.inr ⟨hkZ, h2⟩, h2⟩⟩

/-- Left-inverse identity $\psi_s^{-1}(\psi_s(X)) = X$ on
$\prod_{m < d} (\emptyset, A_m)^\omega$ when $s_m < A_m$. -/
theorem ellentuckStemStrip_ellentuckStemTranslate_of_mem {d : ℕ∞}
    {s : CubeIdx d → Finset ℕ} {A : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) {X : CubeIdx d → InfSubNat}
    (hX : X ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) :
    ellentuckStemStrip s (ellentuckStemTranslate s X) = X := by
  funext m
  have hXm : (X m : Set ℕ) ⊆ A m := by
    have hm := hX m (mem_univ m)
    dsimp only at hm
    rwa [ellentuckSet_empty, mem_infSubCube_iff] at hm
  simpa [InfSubNat.dropFinset_eq_self_of_finsetLtInfSub ((hsA m).mono_right hXm)] using
    dropFinset_appendFinset_self (s m) (X m)

/-- Right-inverse identity $\psi_s(\psi_s^{-1}(Y)) = Y$ on $\prod_{m < d} (s_m, A_m)^\omega$
when $s_m < A_m$. -/
theorem ellentuckStemTranslate_ellentuckStemStrip_of_mem {d : ℕ∞}
    {s : CubeIdx d → Finset ℕ} {A : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) {Y : CubeIdx d → InfSubNat}
    (hY : Y ∈ Set.univ.pi fun m ↦ ellentuckSet (s m) (A m)) :
    ellentuckStemTranslate s (ellentuckStemStrip s Y) = Y := by
  funext m
  have hYm := (mem_ellentuckSet_iff_max_lt_min (hsA m)).mp (hY m (mem_univ m))
  apply SetLike.ext
  intro k
  simp only [ellentuckStemTranslate_apply, ellentuckStemStrip_apply,
    InfSubNat.mem_appendFinset_iff, InfSubNat.mem_dropFinset_iff, InfSubNat.dropFinset_dropFinset,
    Finset.union_idempotent]
  refine ⟨fun h ↦ h.elim (fun hks ↦ hYm.1 hks) And.left, fun hkY ↦ ?_⟩
  by_cases hks : k ∈ s m
  · exact Or.inl hks
  · exact Or.inr ⟨hkY, fun a ha ↦ hYm.2.2 a ha k ⟨hkY, hks⟩⟩

/-- Image identity $\psi_s\bigl(\prod_m (\emptyset, B_m)^\omega\bigr) =
\prod_m (s_m, B_m)^\omega$ whenever $B_m \subseteq A_m$ and $s_m < A_m$. -/
theorem image_ellentuckStemTranslate_pi_empty {d : ℕ∞}
    {s : CubeIdx d → Finset ℕ} {A B : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) (hBA : ∀ m, (B m : Set ℕ) ⊆ A m) :
    ellentuckStemTranslate s '' (Set.univ.pi fun m ↦ ellentuckSet ∅ (B m)) =
      Set.univ.pi fun m ↦ ellentuckSet (s m) (B m) := by
  have hsB : ∀ m, FinsetLtInfSub (s m) (B m) := fun m ↦ (hsA m).mono_right (hBA m)
  ext Y
  refine ⟨?_, fun hY ↦ ⟨ellentuckStemStrip s Y, fun m _ ↦ ?_,
    ellentuckStemTranslate_ellentuckStemStrip_of_mem hsB hY⟩⟩
  · rintro ⟨X, hX, rfl⟩ m _
    have hXB : (X m : Set ℕ) ⊆ B m := by
      have hm := hX m (mem_univ m)
      dsimp only at hm
      rwa [ellentuckSet_empty, mem_infSubCube_iff] at hm
    have hdrop : (X m).dropFinset (s m) = X m :=
      InfSubNat.dropFinset_eq_self_of_finsetLtInfSub ((hsB m).mono_right hXB)
    rw [ellentuckStemTranslate_apply, hdrop, mem_ellentuckSet_iff_max_lt_min (hsB m)]
    refine ⟨fun _ hk ↦ InfSubNat.mem_appendFinset_iff.mpr (Or.inl hk),
      fun k hk ↦ (InfSubNat.mem_appendFinset_iff.mp hk).elim Or.inr fun hkX ↦ Or.inl (hXB hkX),
      fun a ha b ⟨hb, hbs⟩ ↦ hsB m a ha b
        (hXB ((InfSubNat.mem_appendFinset_iff.mp hb).resolve_left hbs))⟩
  · have hYm := (mem_ellentuckSet_iff_max_lt_min (hsB m)).mp (hY m (mem_univ m))
    dsimp only
    rw [ellentuckSet_empty, mem_infSubCube_iff]
    intro k hk
    have hk' := InfSubNat.mem_dropFinset_iff.mp hk
    have hks : k ∉ s m := fun hks ↦ (lt_irrefl k) (hk'.2 k hks)
    exact (hYm.2.1 hk'.1).resolve_right hks

private lemma finsetLtInfSub_union_of_pi_subset_pi_empty {d : ℕ∞}
    {s t : CubeIdx d → Finset ℕ} {A C : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) (htC : ∀ m, FinsetLtInfSub (t m) (C m))
    (hsub : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
      Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) (m : CubeIdx d) :
    ((t m : Set ℕ) ⊆ A m ∧ (C m : Set ℕ) ⊆ A m) ∧ FinsetLtInfSub (s m ∪ t m) (C m) := by
  let Z : CubeIdx d → InfSubNat := fun k ↦ InfSubNat.appendFinset (t k) (C k)
  have hZ : Z ∈ Set.univ.pi fun k ↦ ellentuckSet (t k) (C k) :=
    fun k _ ↦ appendFinset_mem_ellentuckSet (htC k)
  have hZA : (Z m : Set ℕ) ⊆ A m := by
    have hm := hsub hZ m (mem_univ m)
    dsimp only at hm
    rwa [ellentuckSet_empty, mem_infSubCube_iff] at hm
  dsimp only [Z] at hZA
  rw [InfSubNat.coe_appendFinset] at hZA
  have hsubA : (t m : Set ℕ) ⊆ A m ∧ (C m : Set ℕ) ⊆ A m :=
    ⟨subset_union_left.trans hZA, subset_union_right.trans hZA⟩
  exact ⟨hsubA, FinsetLtInfSub.union_iff.mpr ⟨(hsA m).mono_right hsubA.2, htC m⟩⟩

/-- General image identity $\psi_s\bigl(\prod_m (t_m, C_m)^\omega\bigr) =
\prod_m (s_m \cup t_m, C_m)^\omega$ when $\prod_m (t_m, C_m)^\omega \subseteq
\prod_m (\emptyset, A_m)^\omega$ and $s_m < A_m$. -/
theorem image_ellentuckStemTranslate_pi {d : ℕ∞}
    {s t : CubeIdx d → Finset ℕ} {A C : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) (htC : ∀ m, FinsetLtInfSub (t m) (C m))
    (hsub : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
      Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) :
    ellentuckStemTranslate s '' (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) =
      Set.univ.pi fun m ↦ ellentuckSet (s m ∪ t m) (C m) := by
  have hinfo := fun m ↦ finsetLtInfSub_union_of_pi_subset_pi_empty hsA htC hsub m
  have hsubA : ∀ m, (t m : Set ℕ) ⊆ A m ∧ (C m : Set ℕ) ⊆ A m := fun m ↦ (hinfo m).1
  have hstC : ∀ m, FinsetLtInfSub (s m ∪ t m) (C m) := fun m ↦ (hinfo m).2
  ext Y
  refine ⟨?_, fun hY ↦ ?_⟩
  · rintro ⟨X, hX, rfl⟩ m _
    have hXA : (X m : Set ℕ) ⊆ A m := by
      have hm := hsub hX m (mem_univ m)
      dsimp only at hm
      rwa [ellentuckSet_empty, mem_infSubCube_iff] at hm
    have hXm := (mem_ellentuckSet_iff_max_lt_min (htC m)).mp (hX m (mem_univ m))
    have hdrop : (X m).dropFinset (s m) = X m :=
      InfSubNat.dropFinset_eq_self_of_finsetLtInfSub ((hsA m).mono_right hXA)
    rw [ellentuckStemTranslate_apply, hdrop, mem_ellentuckSet_iff_max_lt_min (hstC m)]
    refine ⟨fun k hk ↦ InfSubNat.mem_appendFinset_iff.mpr
      ((Finset.mem_union.mp hk).elim Or.inl fun hkt ↦ Or.inr (hXm.1 hkt)),
      fun k hk ↦ ?_, fun a ha b ⟨hb, habs⟩ ↦ ?_⟩
    · rcases InfSubNat.mem_appendFinset_iff.mp hk with hks | hkX
      · exact Or.inr (Finset.mem_union_left _ hks)
      · exact (hXm.2.1 hkX).elim Or.inl (Or.inr ∘ Finset.mem_union_right _)
    · have hbs : b ∉ s m := fun h ↦ habs (Finset.mem_union_left _ h)
      have hbt : b ∉ t m := fun h ↦ habs (Finset.mem_union_right _ h)
      have hbX : b ∈ X m := (InfSubNat.mem_appendFinset_iff.mp hb).resolve_left hbs
      rcases Finset.mem_union.mp ha with has | hat
      · exact hsA m a has b (hXA hbX)
      · exact hXm.2.2 a hat b ⟨hbX, hbt⟩
  · refine ⟨ellentuckStemStrip s Y, fun m _ ↦ ?_, ?_⟩
    · have hYm := (mem_ellentuckSet_iff_max_lt_min (hstC m)).mp (hY m (mem_univ m))
      rw [ellentuckStemStrip_apply, mem_ellentuckSet_iff_max_lt_min (htC m)]
      refine ⟨fun k hkt ↦ InfSubNat.mem_dropFinset_iff.mpr
        ⟨hYm.1 (Finset.mem_union_right _ hkt), fun a ha ↦ hsA m a ha k ((hsubA m).1 hkt)⟩,
        fun k hk ↦ ?_, fun a hat b ⟨hb, hbt⟩ ↦ ?_⟩
      · have hk' := InfSubNat.mem_dropFinset_iff.mp hk
        have hks : k ∉ s m := fun h ↦ (lt_irrefl k) (hk'.2 k h)
        rcases hYm.2.1 hk'.1 with hkC | hkst
        · exact Or.inl hkC
        · exact Or.inr ((Finset.mem_union.mp hkst).resolve_left hks)
      · have hb' := InfSubNat.mem_dropFinset_iff.mp hb
        have hbs : b ∉ s m := fun h ↦ (lt_irrefl b) (hb'.2 b h)
        have hbst : b ∉ s m ∪ t m := fun h ↦ (Finset.mem_union.mp h).elim hbs hbt
        exact hYm.2.2 a (Finset.mem_union_right _ hat) b ⟨hb'.1, hbst⟩
    · refine ellentuckStemTranslate_ellentuckStemStrip_of_mem hsA fun m _ ↦ ?_
      have hYm := (mem_ellentuckSet_iff_max_lt_min (hstC m)).mp (hY m (mem_univ m))
      rw [mem_ellentuckSet_iff_max_lt_min (hsA m)]
      refine ⟨fun k hk ↦ hYm.1 (Finset.mem_union_left _ hk), fun k hk ↦ ?_,
        fun a ha b ⟨hb, hbs⟩ ↦ ?_⟩
      · rcases hYm.2.1 hk with hkC | hkst
        · exact Or.inl ((hsubA m).2 hkC)
        · exact (Finset.mem_union.mp hkst).elim Or.inr (fun hkt ↦ Or.inl ((hsubA m).1 hkt))
      · rcases hYm.2.1 hb with hbC | hbst
        · exact hsA m a ha b ((hsubA m).2 hbC)
        · exact hsA m a ha b ((hsubA m).1 ((Finset.mem_union.mp hbst).resolve_left hbs))

/-- Image of any Ellentuck subcube $U \subseteq \prod_m (\emptyset, A_m)^\omega$ under
`ellentuckStemTranslate s` is an Ellentuck subcube of $\prod_m (s_m, A_m)^\omega$. -/
theorem image_ellentuckStemTranslate_mem_ellentuckCubes {d : ℕ∞}
    {s : CubeIdx d → Finset ℕ} {A : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) {U : Set (CubeIdx d → InfSubNat)}
    (hU : U ∈ ellentuckCubes d) (hUA : U ⊆ Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) :
    ellentuckStemTranslate s '' U ∈ ellentuckCubes d ∧
      ellentuckStemTranslate s '' U ⊆ Set.univ.pi fun m ↦ ellentuckSet (s m) (A m) := by
  rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hU ⊢
  rcases hU with ⟨t, C, htC, rfl⟩
  have hstC : ∀ m, FinsetLtInfSub (s m ∪ t m) (C m) := fun m ↦
    (finsetLtInfSub_union_of_pi_subset_pi_empty hsA htC hUA m).2
  refine ⟨⟨fun m ↦ s m ∪ t m, C, hstC, image_ellentuckStemTranslate_pi hsA htC hUA⟩, ?_⟩
  rw [← image_ellentuckStemTranslate_pi_empty hsA (fun _ ↦ Subset.rfl)]
  exact image_mono hUA

/-- Image of any Ellentuck subcube $V \subseteq \prod_m (s_m, A_m)^\omega$ under
`ellentuckStemStrip s` is an Ellentuck subcube of $\prod_m (\emptyset, A_m)^\omega$ satisfying
$\psi_s(\psi_s^{-1}(V)) = V$. -/
theorem image_ellentuckStemStrip_mem_ellentuckCubes {d : ℕ∞}
    {s : CubeIdx d → Finset ℕ} {A : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) {V : Set (CubeIdx d → InfSubNat)}
    (hV : V ∈ ellentuckCubes d) (hVA : V ⊆ Set.univ.pi fun m ↦ ellentuckSet (s m) (A m)) :
    ellentuckStemStrip s '' V ∈ ellentuckCubes d ∧
      ellentuckStemStrip s '' V ⊆ (Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) ∧
      ellentuckStemTranslate s '' (ellentuckStemStrip s '' V) = V := by
  classical
  rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hV ⊢
  rcases hV with ⟨t, C, htC, rfl⟩
  have hst :
      ∀ m, s m ⊆ t m ∧ ((t m \ s m : Finset ℕ) : Set ℕ) ⊆ A m ∧ (C m : Set ℕ) ⊆ A m := by
    intro m
    let W : CubeIdx d → InfSubNat := fun k ↦
      InfSubNat.appendFinset (t k) ((C k).dropFinset (s k))
    have hW_mem : W ∈ Set.univ.pi fun k ↦ ellentuckSet (t k) (C k) := fun k _ ↦
      ellentuckSet_mono_right (t k) ((C k).dropFinset_subset (s k))
        (appendFinset_mem_ellentuckSet ((htC k).mono_right ((C k).dropFinset_subset (s k))))
    have hWA := (mem_ellentuckSet_iff_max_lt_min (hsA m)).mp (hVA hW_mem m (mem_univ m))
    have hsm_tm : s m ⊆ t m := fun a ha ↦ by
      rcases InfSubNat.mem_appendFinset_iff.mp (hWA.1 ha) with hat | hadrop
      · exact hat
      · exact False.elim ((lt_irrefl a) ((InfSubNat.mem_dropFinset_iff.mp hadrop).2 a ha))
    have hZA := (mem_ellentuckSet_iff_max_lt_min (hsA m)).mp
      (hVA (fun k _ ↦ appendFinset_mem_ellentuckSet (htC k)) m (mem_univ m))
    refine ⟨hsm_tm, fun k hk ↦ ?_, fun k hkC ↦ ?_⟩
    · have hk' := Finset.mem_sdiff.mp hk
      exact (hZA.2.1 (InfSubNat.mem_appendFinset_iff.mpr (Or.inl hk'.1))).resolve_right hk'.2
    · have hks : k ∉ s m := fun h ↦ (lt_irrefl k) (htC m k (hsm_tm h) k hkC)
      exact (hZA.2.1 (InfSubNat.mem_appendFinset_iff.mpr (Or.inr hkC))).resolve_right hks
  let t' : CubeIdx d → Finset ℕ := fun m ↦ t m \ s m
  have ht'C : ∀ m, FinsetLtInfSub (t' m) (C m) := fun m ↦ (htC m).mono_left Finset.sdiff_subset
  let U : Set (CubeIdx d → InfSubNat) := Set.univ.pi fun m ↦ ellentuckSet (t' m) (C m)
  have hUA : U ⊆ Set.univ.pi fun m ↦ ellentuckSet ∅ (A m) := fun X hX m _ ↦ by
    have hXm := (mem_ellentuckSet_iff_max_lt_min (ht'C m)).mp (hX m (mem_univ m))
    dsimp only
    rw [ellentuckSet_empty, mem_infSubCube_iff]
    exact fun k hkX ↦
      (hXm.2.1 hkX).elim (fun hkC ↦ (hst m).2.2 hkC) (fun hkt' ↦ (hst m).2.1 hkt')
  have hunion : ∀ m, s m ∪ t' m = t m := fun m ↦ Finset.union_sdiff_of_subset (hst m).1
  have htr_U :
      ellentuckStemTranslate s '' U = Set.univ.pi fun m ↦ ellentuckSet (t m) (C m) := by
    simpa only [hunion] using image_ellentuckStemTranslate_pi hsA ht'C hUA
  have hstrip_eq :
      ellentuckStemStrip s '' (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) = U := by
    rw [← htr_U, ← image_comp]
    ext X
    refine ⟨?_, fun hX ↦
      ⟨X, hX, ellentuckStemStrip_ellentuckStemTranslate_of_mem hsA (hUA hX)⟩⟩
    rintro ⟨X', hX', rfl⟩
    simpa [Function.comp_apply,
      ellentuckStemStrip_ellentuckStemTranslate_of_mem hsA (hUA hX')] using hX'
  exact ⟨⟨t', C, ht'C, hstrip_eq⟩, hstrip_eq ▸ hUA, by rw [hstrip_eq, htr_U]⟩

end EllentuckStemTranslation

section StemMarczewskiR

/-- A subset $S \subseteq ([\omega]^\omega)^d$ has the **stem-preserving $(r^d)$-property** if
every Ellentuck $d$-cube $\prod_{m < d} (s_m, A_m)^\omega$ contains a subcube
$\prod_{m < d} (s_m, B_m)^\omega$ ($B_m \subseteq A_m$) contained in or disjoint from $S$. -/
def IsStemMarczewskiR {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) : Prop :=
  ∀ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
    (∀ m, FinsetLtInfSub (s m) (A m)) →
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
      ((Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ S ∨
        Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) S)

/-- Definitional unfolding of `IsStemMarczewskiR`. -/
lemma isStemMarczewskiR_def {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) :
    IsStemMarczewskiR S =
      (∀ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (s m) (A m)) →
        ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
          ((Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ S ∨
            Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) S)) := by
  rfl

/-- Unfolding characterization of `IsStemMarczewskiR`. -/
@[simp, grind =]
lemma isStemMarczewskiR_iff {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsStemMarczewskiR S ↔
      ∀ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (s m) (A m)) →
        ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
          ((Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ S ∨
            Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) S) := by
  exact Iff.rfl

/-- A subset $S \subseteq ([\omega]^\omega)^d$ has the **stem-preserving $(r^d_0)$-property** if
every Ellentuck $d$-cube $\prod_{m < d} (s_m, A_m)^\omega$ contains a subcube
$\prod_{m < d} (s_m, B_m)^\omega$ ($B_m \subseteq A_m$) disjoint from $S$. -/
def IsStemMarczewskiRNull {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) : Prop :=
  ∀ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
    (∀ m, FinsetLtInfSub (s m) (A m)) →
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
      Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) S

/-- Definitional unfolding of `IsStemMarczewskiRNull`. -/
lemma isStemMarczewskiRNull_def {d : ℕ∞} (S : Set (CubeIdx d → InfSubNat)) :
    IsStemMarczewskiRNull S =
      (∀ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (s m) (A m)) →
        ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) S) := by
  rfl

/-- Unfolding characterization of `IsStemMarczewskiRNull`. -/
@[simp, grind =]
lemma isStemMarczewskiRNull_iff {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsStemMarczewskiRNull S ↔
      ∀ (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat),
        (∀ m, FinsetLtInfSub (s m) (A m)) →
        ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) S := by
  exact Iff.rfl

/-- Stem-preserving $(r^d)$-measurability of functions $([\omega]^\omega)^d \to Y$. -/
def IsStemMarczewskiRMeasurable {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (f : (CubeIdx d → InfSubNat) → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsStemMarczewskiR (f ⁻¹' U)

/-- Definitional unfolding of `IsStemMarczewskiRMeasurable`. -/
lemma isStemMarczewskiRMeasurable_def {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (f : (CubeIdx d → InfSubNat) → Y) :
    IsStemMarczewskiRMeasurable f =
      (∀ U : Set Y, IsOpen U → IsStemMarczewskiR (f ⁻¹' U)) := by
  rfl

/-- Unfolding characterization of `IsStemMarczewskiRMeasurable`. -/
@[simp, grind =]
lemma isStemMarczewskiRMeasurable_iff {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} :
    IsStemMarczewskiRMeasurable f ↔ ∀ U : Set Y, IsOpen U → IsStemMarczewskiR (f ⁻¹' U) := by
  exact Iff.rfl

/-- The empty set satisfies `IsStemMarczewskiRNull` in every dimension. -/
@[grind .]
lemma isStemMarczewskiRNull_empty (d : ℕ∞) :
    IsStemMarczewskiRNull (d := d) ∅ := fun _ A _ ↦
  ⟨A, fun _ ↦ Subset.rfl, disjoint_bot_right⟩

/-- Every set in `IsStemMarczewskiRNull` lies in `IsStemMarczewskiR`. -/
lemma IsStemMarczewskiRNull.isStemMarczewskiR {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)}
    (hS : IsStemMarczewskiRNull S) : IsStemMarczewskiR S := fun s A hsA ↦
  let ⟨B, hBA, hD⟩ := hS s A hsA
  ⟨B, hBA, Or.inr hD⟩

/-- The empty set satisfies `IsStemMarczewskiR` in every dimension. -/
@[grind .]
lemma isStemMarczewskiR_empty (d : ℕ∞) : IsStemMarczewskiR (d := d) ∅ :=
  (isStemMarczewskiRNull_empty d).isStemMarczewskiR

/-- The whole space satisfies `IsStemMarczewskiR` in every dimension. -/
@[grind .]
lemma isStemMarczewskiR_univ (d : ℕ∞) : IsStemMarczewskiR (d := d) Set.univ := fun _ A _ ↦
  ⟨A, fun _ ↦ Subset.rfl, Or.inl (subset_univ _)⟩

/-- `IsStemMarczewskiRNull` is downward closed under subsets. -/
lemma IsStemMarczewskiRNull.mono {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hB : IsStemMarczewskiRNull B) (hsub : A ⊆ B) : IsStemMarczewskiRNull A :=
  fun s C hsC ↦ let ⟨D, hDC, hD⟩ := hB s C hsC; ⟨D, hDC, hD.mono_right hsub⟩

/-- `IsStemMarczewskiRNull` is closed under binary unions. -/
lemma IsStemMarczewskiRNull.union {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hA : IsStemMarczewskiRNull A) (hB : IsStemMarczewskiRNull B) :
    IsStemMarczewskiRNull (A ∪ B) := by
  intro s C hsC
  obtain ⟨D₁, hD₁C, hdisj₁⟩ := hA s C hsC
  obtain ⟨D₂, hD₂D₁, hdisj₂⟩ := hB s D₁ (fun m ↦ (hsC m).mono_right (hD₁C m))
  have hpi : (Set.univ.pi fun m ↦ ellentuckSet (s m) (D₂ m)) ⊆
      Set.univ.pi fun m ↦ ellentuckSet (s m) (D₁ m) :=
    fun f hf m _ ↦ ellentuckSet_mono_right (s m) (hD₂D₁ m) (hf m (mem_univ m))
  exact ⟨D₂, fun m ↦ (hD₂D₁ m).trans (hD₁C m),
    disjoint_union_right.mpr ⟨hdisj₁.mono_left hpi, hdisj₂⟩⟩

/-- Intersections with a left factor in `IsStemMarczewskiRNull` lie in
`IsStemMarczewskiRNull`. -/
lemma IsStemMarczewskiRNull.inter_left {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hA : IsStemMarczewskiRNull A) : IsStemMarczewskiRNull (A ∩ B) :=
  hA.mono inter_subset_left

/-- Intersections with a right factor in `IsStemMarczewskiRNull` lie in
`IsStemMarczewskiRNull`. -/
lemma IsStemMarczewskiRNull.inter_right {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hB : IsStemMarczewskiRNull B) : IsStemMarczewskiRNull (A ∩ B) :=
  hB.mono inter_subset_right

/-- Set differences with a minuend in `IsStemMarczewskiRNull` lie in
`IsStemMarczewskiRNull`. -/
lemma IsStemMarczewskiRNull.sdiff {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hA : IsStemMarczewskiRNull A) : IsStemMarczewskiRNull (A \ B) :=
  hA.mono sdiff_subset

/-- `IsStemMarczewskiR` is closed under complements. -/
lemma IsStemMarczewskiR.compl {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)}
    (hS : IsStemMarczewskiR S) : IsStemMarczewskiR Sᶜ := fun s A hsA ↦ by
  obtain ⟨B, hBA, hsub | hdisj⟩ := hS s A hsA
  · exact ⟨B, hBA, Or.inr (disjoint_compl_right_iff_subset.mpr hsub)⟩
  · exact ⟨B, hBA, Or.inl (subset_compl_iff_disjoint_right.mpr hdisj)⟩

/-- Complementation invariance of `IsStemMarczewskiR`. -/
@[grind =]
lemma isStemMarczewskiR_compl_iff {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)} :
    IsStemMarczewskiR Sᶜ ↔ IsStemMarczewskiR S :=
  ⟨fun h ↦ compl_compl S ▸ h.compl, IsStemMarczewskiR.compl⟩

/-- `IsStemMarczewskiR` is closed under binary intersections. -/
lemma IsStemMarczewskiR.inter {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hA : IsStemMarczewskiR A) (hB : IsStemMarczewskiR B) : IsStemMarczewskiR (A ∩ B) := by
  intro s C hsC
  obtain ⟨D₁, hD₁C, hD₁A | hD₁disj⟩ := hA s C hsC
  · obtain ⟨D₂, hD₂D₁, hD₂B | hD₂disj⟩ := hB s D₁ (fun m ↦ (hsC m).mono_right (hD₁C m))
    · have hpi : (Set.univ.pi fun m ↦ ellentuckSet (s m) (D₂ m)) ⊆
          Set.univ.pi fun m ↦ ellentuckSet (s m) (D₁ m) :=
        fun f hf m _ ↦ ellentuckSet_mono_right (s m) (hD₂D₁ m) (hf m (mem_univ m))
      exact ⟨D₂, fun m ↦ (hD₂D₁ m).trans (hD₁C m),
        Or.inl (subset_inter (hpi.trans hD₁A) hD₂B)⟩
    · exact ⟨D₂, fun m ↦ (hD₂D₁ m).trans (hD₁C m),
        Or.inr (hD₂disj.mono_right inter_subset_right)⟩
  · exact ⟨D₁, hD₁C, Or.inr (hD₁disj.mono_right inter_subset_left)⟩

/-- `IsStemMarczewskiR` is closed under binary unions. -/
lemma IsStemMarczewskiR.union {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hA : IsStemMarczewskiR A) (hB : IsStemMarczewskiR B) : IsStemMarczewskiR (A ∪ B) := by
  rw [← isStemMarczewskiR_compl_iff, compl_union]
  exact hA.compl.inter hB.compl

/-- `IsStemMarczewskiR` is closed under set differences. -/
lemma IsStemMarczewskiR.sdiff {d : ℕ∞} {A B : Set (CubeIdx d → InfSubNat)}
    (hA : IsStemMarczewskiR A) (hB : IsStemMarczewskiR B) : IsStemMarczewskiR (A \ B) :=
  hA.inter hB.compl

/-- Stem-preserving `IsStemMarczewskiRNull` implies `IsMarczewskiRNull`. -/
theorem IsStemMarczewskiRNull.isMarczewskiRNull {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)}
    (hS : IsStemMarczewskiRNull S) : IsMarczewskiRNull S := by
  rw [isMarczewskiRNull_iff_disjoint]
  intro P hP
  rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hP
  rcases hP with ⟨s, A, hsA, rfl⟩
  obtain ⟨B, hBA, hdisj⟩ := hS s A hsA
  exact ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) (B m),
    mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr
      ⟨s, B, fun m ↦ (hsA m).mono_right (hBA m), rfl⟩),
    fun f hf m _ ↦ ellentuckSet_mono_right (s m) (hBA m) (hf m (mem_univ m)), hdisj⟩

/-- Stem-preserving `IsStemMarczewskiR` implies `IsMarczewskiR`. -/
theorem IsStemMarczewskiR.isMarczewskiR {d : ℕ∞} {S : Set (CubeIdx d → InfSubNat)}
    (hS : IsStemMarczewskiR S) : IsMarczewskiR S := by
  rw [isMarczewskiR_iff_subset_or_disjoint]
  intro P hP
  rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hP
  rcases hP with ⟨s, A, hsA, rfl⟩
  obtain ⟨B, hBA, hsub⟩ := hS s A hsA
  exact ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) (B m),
    mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr
      ⟨s, B, fun m ↦ (hsA m).mono_right (hBA m), rfl⟩),
    fun f hf m _ ↦ ellentuckSet_mono_right (s m) (hBA m) (hf m (mem_univ m)), hsub⟩

/-- Stem-preserving `IsStemMarczewskiRMeasurable` implies `IsMarczewskiRMeasurable`. -/
theorem IsStemMarczewskiRMeasurable.isMarczewskiRMeasurable {d : ℕ∞} {Y : Type*}
    [TopologicalSpace Y] {f : (CubeIdx d → InfSubNat) → Y}
    (hf : IsStemMarczewskiRMeasurable f) : IsMarczewskiRMeasurable f := by
  rw [isMarczewskiRMeasurable_iff]
  intro U hU
  exact (isStemMarczewskiRMeasurable_iff.mp hf U hU).isMarczewskiR

private lemma eq_univ_of_mem_ellentuckCubes_zero {Q : Set (CubeIdx 0 → InfSubNat)}
    (hQ : Q ∈ ellentuckCubes 0) : Q = Set.univ := by
  have hemp : ∀ m : CubeIdx 0, False := fun m ↦ absurd m.2 (not_lt_of_ge zero_le)
  exact eq_univ_of_forall fun f ↦ by
    obtain ⟨g, hg⟩ := (mem_ellentuckCubes_iff.mp hQ).nonempty
    convert hg
    funext m
    exact False.elim (hemp m)

/-- Equivalence between `IsStemMarczewskiRNull` and `IsMarczewskiRNull` for $d \le 1$. -/
theorem isStemMarczewskiRNull_iff_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : Set (CubeIdx d → InfSubNat)} :
    IsStemMarczewskiRNull S ↔ IsMarczewskiRNull S := by
  refine ⟨IsStemMarczewskiRNull.isMarczewskiRNull, fun hS s A hsA ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    rw [isMarczewskiRNull_iff_disjoint] at hS
    obtain ⟨Q, hQ, -, hQD⟩ := hS Set.univ (mem_ellentuckCubes_iff.mpr (isEllentuckCube_univ 0))
    exact ⟨A, fun _ ↦ Subset.rfl,
      (eq_univ_of_mem_ellentuckCubes_zero hQ ▸ hQD).mono_left (subset_univ _)⟩
  · have hd1 : d = 1 := le_antisymm hd (Order.one_le_iff_ne_zero.mpr hd0)
    subst hd1
    let e : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext f; simp
    have hRN : IsRamseyNull (e.symm ⁻¹' S) := isMarczewskiRNull_one_iff.mp (hpre ▸ hS)
    let i0 : CubeIdx 1 := default
    obtain ⟨Z, hZA, hZD⟩ := isRamseyNull_iff.mp hRN (s i0) (A i0) (hsA i0)
    refine ⟨fun _ ↦ Z, fun m ↦ Subsingleton.elim m i0 ▸ hZA,
      Set.disjoint_left.mpr fun f hf hfS ↦ ?_⟩
    have hf_eq : e.symm (f i0) = f :=
      funext fun m ↦ congrArg f (Subsingleton.elim i0 m)
    exact Set.disjoint_left.mp hZD (hf i0 (mem_univ i0)) (by simpa [hf_eq] using hfS)

/-- Equivalence between `IsStemMarczewskiR` and `IsMarczewskiR` for $d \le 1$. -/
theorem isStemMarczewskiR_iff_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {S : Set (CubeIdx d → InfSubNat)} :
    IsStemMarczewskiR S ↔ IsMarczewskiR S := by
  refine ⟨IsStemMarczewskiR.isMarczewskiR, fun hS s A hsA ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    rw [isMarczewskiR_iff_subset_or_disjoint] at hS
    obtain ⟨Q, hQ, -, hQS | hQD⟩ :=
      hS Set.univ (mem_ellentuckCubes_iff.mpr (isEllentuckCube_univ 0))
    · exact ⟨A, fun _ ↦ Subset.rfl,
        Or.inl ((subset_univ _).trans (eq_univ_of_mem_ellentuckCubes_zero hQ ▸ hQS))⟩
    · exact ⟨A, fun _ ↦ Subset.rfl,
        Or.inr ((eq_univ_of_mem_ellentuckCubes_zero hQ ▸ hQD).mono_left (subset_univ _))⟩
  · have hd1 : d = 1 := le_antisymm hd (Order.one_le_iff_ne_zero.mpr hd0)
    subst hd1
    let e : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext f; simp
    have hCR : IsCompletelyRamsey (e.symm ⁻¹' S) := isMarczewskiR_one_iff.mp (hpre ▸ hS)
    let i0 : CubeIdx 1 := default
    obtain ⟨Z, hZA, hZsub | hZdisj⟩ := isCompletelyRamsey_iff.mp hCR (s i0) (A i0) (hsA i0)
    · refine ⟨fun _ ↦ Z, fun m ↦ Subsingleton.elim m i0 ▸ hZA, Or.inl fun f hf ↦ ?_⟩
      have hf_eq : e.symm (f i0) = f :=
        funext fun m ↦ congrArg f (Subsingleton.elim i0 m)
      simpa [hf_eq] using hZsub (hf i0 (mem_univ i0))
    · refine ⟨fun _ ↦ Z, fun m ↦ Subsingleton.elim m i0 ▸ hZA,
        Or.inr (Set.disjoint_left.mpr fun f hf hfS ↦ ?_)⟩
      have hf_eq : e.symm (f i0) = f :=
        funext fun m ↦ congrArg f (Subsingleton.elim i0 m)
      exact Set.disjoint_left.mp hZdisj (hf i0 (mem_univ i0)) (by simpa [hf_eq] using hfS)

/-- Equivalence between `IsStemMarczewskiRMeasurable` and `IsMarczewskiRMeasurable` for
$d \le 1$. -/
theorem isStemMarczewskiRMeasurable_iff_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {Y : Type*} [TopologicalSpace Y] {f : (CubeIdx d → InfSubNat) → Y} :
    IsStemMarczewskiRMeasurable f ↔ IsMarczewskiRMeasurable f := by
  rw [isStemMarczewskiRMeasurable_iff, isMarczewskiRMeasurable_iff]
  exact forall₂_congr fun U _ ↦ isStemMarczewskiR_iff_of_le_one hd

end StemMarczewskiR

end Papers.arxiv_2506_06458

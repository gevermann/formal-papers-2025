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

public import Papers.arxiv_2506_06458.EllentuckFusion
public import Papers.arxiv_2506_06458.AdditiveFamilies

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Bases

/-!
# Stem-Preserving Ellentuck Disjoint-Additive Theory and Continuity Reductions

This module formalizes the stem-preserving Ellentuck disjoint-additive theory, Bernstein union
theorem, and continuous reduction theorem for $(r^d)$-measurable functions into arbitrary
pseudometric spaces from Hołubowski and Kusiński (`arXiv:2506.06458v2`), together with the
one-dimensional characterization of completely Ramsey measurability and a counterexample to the
uncompactified bounded-diameter proof step.

## Main declarations

- `Papers.arxiv_2506_06458.IsStemMarczewskiRAdditive`,
  `Papers.arxiv_2506_06458.IsMarczewskiRAdditive`,
  `Papers.arxiv_2506_06458.isClosed_ellentuckCube`
- `Papers.arxiv_2506_06458.card_inter_ellentuckCube_eq_continuum_of_disjoint_r_additive`,
  `Papers.arxiv_2506_06458.isStemMarczewskiRNull_iUnion_of_disjoint_r_additive`,
  `Papers.arxiv_2506_06458.isMarczewskiRNull_iUnion_of_disjoint_r_additive_of_le_one`
- `Papers.arxiv_2506_06458.exists_ellentuckCube_subset_continuousOn_of_compactSpace`,
  `Papers.arxiv_2506_06458.exists_ellentuckCube_subset_continuousOn`,
  `Papers.arxiv_2506_06458.exists_ellentuckCube_subset_continuousOn'`,
  `Papers.arxiv_2506_06458.exists_ellentuckCube_subset_continuousOn_of_le_one`
- `Papers.arxiv_2506_06458.isCompletelyRamseyMeasurable_iff_forall_ellentuckSet_continuousOn`
- `Papers.arxiv_2506_06458.not_exists_empty_stem_ediam_lt_one_min_real`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 1 (Theorem 2, L118–120):
  `isCompletelyRamseyMeasurable_iff_forall_ellentuckSet_continuousOn`.
- Section 1 & Section 3 (Theorem `\ref{thm:r-property}`, L133–137 & L647–707):
  `exists_ellentuckCube_subset_continuousOn_of_compactSpace`,
  `exists_ellentuckCube_subset_continuousOn`, `exists_ellentuckCube_subset_continuousOn'`,
  `exists_ellentuckCube_subset_continuousOn_of_le_one`.
- Section 3 (Lemma 2, L610–640):
  `IsStemMarczewskiRAdditive`, `card_inter_ellentuckCube_eq_continuum_of_disjoint_r_additive`.
- Section 3 (Corollary 4, L643–645):
  `isStemMarczewskiRNull_iUnion_of_disjoint_r_additive`,
  `isMarczewskiRNull_iUnion_of_disjoint_r_additive_of_le_one`.

## Formalization Notes

- Section 3 (L658–664, L685–688): shrinking an empty-stem cube ($\alpha^k = \emptyset$) directly
  into a single open set of diameter $< 1/(n+1)$ fails for $f(X) = \min(X_0)$ into $\mathbb{R}$
  (`not_exists_empty_stem_ediam_lt_one_min_real`); finite-support separability reduction followed
  by compactification into $[0, 1]^{\mathbb{N}}$ yields the full stem-preserving continuity
  reduction for arbitrary pseudometric targets (`exists_ellentuckCube_subset_continuousOn`).
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology TopologicalSpace Descriptive Cardinal
open scoped Cardinal ENNReal Papers.arxiv_2506_06458

section EllentuckDisjointAdditive

/-- A family of sets $A : I \to \mathcal{P}(([\omega]^\omega)^d)$ is **stem-preserving
$(r^d)$-additive** if every subunion $\bigcup_{i \in J} A_i$ satisfies `IsStemMarczewskiR`. -/
def IsStemMarczewskiRAdditive {d : ℕ∞} {I : Type*}
    (A : I → Set (CubeIdx d → InfSubNat)) : Prop :=
  ∀ J : Set I, IsStemMarczewskiR (⋃ i ∈ J, A i)

/-- Definitional unfolding of `IsStemMarczewskiRAdditive`. -/
lemma isStemMarczewskiRAdditive_def {d : ℕ∞} {I : Type*}
    (A : I → Set (CubeIdx d → InfSubNat)) :
    IsStemMarczewskiRAdditive A = ∀ J : Set I, IsStemMarczewskiR (⋃ i ∈ J, A i) := by
  rfl

/-- Unfolding characterization of `IsStemMarczewskiRAdditive`. -/
@[simp, grind =]
lemma isStemMarczewskiRAdditive_iff {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} :
    IsStemMarczewskiRAdditive A ↔ ∀ J : Set I, IsStemMarczewskiR (⋃ i ∈ J, A i) := by
  exact Iff.rfl

/-- A family of sets $A : I \to \mathcal{P}(([\omega]^\omega)^d)$ is **$(r^d)$-additive** if every
subunion $\bigcup_{i \in J} A_i$ belongs to $(r^d)$. -/
abbrev IsMarczewskiRAdditive {d : ℕ∞} {I : Type*}
    (A : I → Set (CubeIdx d → InfSubNat)) : Prop :=
  IsBurstinAdditive (ellentuckCubes d) A

/-- Definitional unfolding of `IsMarczewskiRAdditive`. -/
lemma isMarczewskiRAdditive_def {d : ℕ∞} {I : Type*}
    (A : I → Set (CubeIdx d → InfSubNat)) :
    IsMarczewskiRAdditive A = IsBurstinAdditive (ellentuckCubes d) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiRAdditive`. -/
lemma isMarczewskiRAdditive_iff {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} :
    IsMarczewskiRAdditive A ↔ ∀ J : Set I, IsMarczewskiR (⋃ i ∈ J, A i) :=
  isBurstinAdditive_iff

/-- Every Ellentuck $d$-cube $\prod_{m < d} [s_m, B_m]$ is closed in the Euclidean product
topology on $([\omega]^\omega)^d$. -/
theorem isClosed_ellentuckCube {d : ℕ∞} (s : CubeIdx d → Finset ℕ) (B : CubeIdx d → InfSubNat) :
    IsClosed (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) :=
  isClosed_set_pi fun m _ ↦ Descriptive.isClosed_ellentuckSet (s m) (B m)

private def stemEllentuckCubes (d : ℕ∞) (s : CubeIdx d → Finset ℕ) :
    Set (Set (CubeIdx d → InfSubNat)) :=
  {U | ∃ B : CubeIdx d → InfSubNat, (∀ m, FinsetLtInfSub (s m) (B m)) ∧
    U = Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)}

private lemma isBurstinAdditive_stemEllentuckCubes {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} (hA : IsStemMarczewskiRAdditive A)
    (s : CubeIdx d → Finset ℕ) :
    IsBurstinAdditive (stemEllentuckCubes d s) A := by
  rw [isBurstinAdditive_iff]; intro J; rw [isMarczewskiBurstin_iff_subset_or_disjoint]
  rintro _ ⟨B, hsB, rfl⟩
  obtain ⟨B', hB'B, hsub⟩ :=
    (isStemMarczewskiR_iff.mp (isStemMarczewskiRAdditive_iff.mp hA J)) s B hsB
  exact ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) (B' m),
    ⟨B', fun m ↦ (hsB m).mono_right (hB'B m), rfl⟩,
    Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (s m) (hB'B m), hsub⟩

private def IsFiniteSupportStem {d : ℕ∞} (u : CubeIdx d → Finset ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → u m = ∅

private def StemNullIn {d : ℕ∞} (StemOK : (CubeIdx d → Finset ℕ) → Prop)
    (Q E : Set (CubeIdx d → InfSubNat)) : Prop :=
  ∀ (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
    StemOK u → (∀ m, FinsetLtInfSub (u m) (D m)) →
    (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ Q →
    ∃ D' : CubeIdx d → InfSubNat, (∀ m, (D' m : Set ℕ) ⊆ D m) ∧
      Disjoint (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) E

private lemma ellentuckCube_subset_info {d : ℕ∞}
    {t t' : CubeIdx d → Finset ℕ} {C C' : CubeIdx d → InfSubNat}
    (htC : ∀ m, FinsetLtInfSub (t m) (C m)) (ht'C' : ∀ m, FinsetLtInfSub (t' m) (C' m))
    (hsub : (Set.univ.pi fun m ↦ ellentuckSet (t' m) (C' m)) ⊆
      Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) (m : CubeIdx d) :
    t m ⊆ t' m ∧ ((t' m \ t m : Finset ℕ) : Set ℕ) ⊆ C m := by
  have hW_mem : (fun k ↦ InfSubNat.appendFinset (t' k) ((C' k).dropFinset (t k))) ∈
      Set.univ.pi fun k ↦ ellentuckSet (t' k) (C' k) := fun k _ ↦
    ellentuckSet_mono_right (t' k) ((C' k).dropFinset_subset (t k))
      (appendFinset_mem_ellentuckSet ((ht'C' k).mono_right ((C' k).dropFinset_subset _)))
  have hWm := (mem_ellentuckSet_iff_max_lt_min (htC m)).mp (hsub hW_mem m (mem_univ m))
  have hZm := (mem_ellentuckSet_iff_max_lt_min (htC m)).mp
    (hsub (fun k _ ↦ appendFinset_mem_ellentuckSet (ht'C' k)) m (mem_univ m))
  refine ⟨fun a ha ↦ (InfSubNat.mem_appendFinset_iff.mp (hWm.1 ha)).resolve_right fun h ↦
    (lt_irrefl a) ((InfSubNat.mem_dropFinset_iff.mp h).2 a ha), fun k hk ↦ ?_⟩
  have hk' := Finset.mem_sdiff.mp hk
  exact (hZm.2.1 (InfSubNat.mem_appendFinset_iff.mpr (Or.inl hk'.1))).resolve_right hk'.2

private lemma ellentuckSet_insert_min_dropUpTo_subset {u : Finset ℕ} {D : InfSubNat}
    (huD : FinsetLtInfSub u D) :
    FinsetLtInfSub (insert D.min u) (D.dropUpTo D.min) ∧
      ellentuckSet (insert D.min u) (D.dropUpTo D.min) ⊆ ellentuckSet u D := by
  have hlt : FinsetLtInfSub (insert D.min u) (D.dropUpTo D.min) := fun a ha b hb ↦ by
    have hb' := InfSubNat.mem_dropUpTo_iff.mp hb
    rcases Finset.mem_insert.mp ha with rfl | hau
    · exact hb'.2
    · exact (huD a hau D.min D.min_mem).trans hb'.2
  refine ⟨hlt, fun X hX ↦ ?_⟩
  have hXm := (mem_ellentuckSet_iff_max_lt_min hlt).mp hX
  rw [mem_ellentuckSet_iff_max_lt_min huD]
  refine ⟨(Finset.coe_subset.mpr (Finset.subset_insert _ _)).trans hXm.1, fun k hkX ↦ ?_,
    fun a ha b ⟨hbX, hbu⟩ ↦ ?_⟩
  · rcases hXm.2.1 hkX with hkD | hkins
    · exact Or.inl (D.dropUpTo_subset _ hkD)
    · exact (Finset.mem_insert.mp hkins).elim (fun h ↦ Or.inl (h ▸ D.min_mem)) Or.inr
  · rcases hXm.2.1 hbX with hbD | hbins
    · exact huD a ha b (D.dropUpTo_subset _ hbD)
    · exact huD a ha b ((Finset.mem_insert.mp hbins).resolve_right hbu ▸ D.min_mem)

private lemma mk_nat_bool_eq_continuum : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]; simp [Cardinal.two_power_aleph0]

private lemma exists_injective_nat_bool_ellentuck (d : ℕ∞) :
    ∃ emb : (CubeIdx d → InfSubNat) → (ℕ → Bool), Injective emb := by
  have hcard : #(CubeIdx d → InfSubNat) ≤ 𝔠 :=
    TauCeti.mk_le_continuum_of_secondCountableTopology (CubeIdx d → InfSubNat)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (hcard.trans_eq mk_nat_bool_eq_continuum.symm)
  exact ⟨f, f.injective⟩

private structure EllentuckTreeNode {d : ℕ∞} {I : Type*}
    (A : I → Set (CubeIdx d → InfSubNat)) (StemOK : (CubeIdx d → Finset ℕ) → Prop)
    (P₀ : Set (CubeIdx d → InfSubNat)) where
  J : Set I
  t : CubeIdx d → Finset ℕ
  C : CubeIdx d → InfSubNat
  ht_ok : StemOK t
  htC : ∀ m, FinsetLtInfSub (t m) (C m)
  hsubP₀ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆ P₀
  hcov : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆ ⋃ i ∈ J, A i

private def ellentuckNodeCube {d : ℕ∞} {I : Type*} {A : I → Set (CubeIdx d → InfSubNat)}
    {StemOK : (CubeIdx d → Finset ℕ) → Prop} {P₀ : Set (CubeIdx d → InfSubNat)}
    (nd : EllentuckTreeNode A StemOK P₀) : Set (CubeIdx d → InfSubNat) :=
  Set.univ.pi fun m ↦ ellentuckSet (nd.t m) (nd.C m)

private noncomputable def ellentuckTreeSplit {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} {StemOK : (CubeIdx d → Finset ℕ) → Prop}
    (hStem_ins : ∀ u n (D : CubeIdx d → InfSubNat), StemOK u →
      StemOK (fun m ↦ if m.1 ≤ n then insert (D m).min (u m) else u m))
    (hStem_fs : ∀ u t, StemOK u →
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = u m) → StemOK t)
    {P₀ : Set (CubeIdx d → InfSubNat)} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, StemNullIn StemOK P₀ (A i))
    (hadd : ∀ (J : Set I) (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
      StemOK u → (∀ m, FinsetLtInfSub (u m) (D m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ →
      ∃ D' : CubeIdx d → InfSubNat, (∀ m, (D' m : Set ℕ) ⊆ D m) ∧
        ((Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ ⋃ i ∈ J, A i ∨
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) (⋃ i ∈ J, A i)))
    {emb : (CubeIdx d → InfSubNat) → (ℕ → Bool)} (hemb : Injective emb)
    (n : ℕ) (nd : EllentuckTreeNode A StemOK P₀) :
    {pr : EllentuckTreeNode A StemOK P₀ × EllentuckTreeNode A StemOK P₀ //
      Disjoint pr.1.J pr.2.J ∧ ellentuckNodeCube pr.1 ⊆ ellentuckNodeCube nd ∧
      ellentuckNodeCube pr.2 ⊆ ellentuckNodeCube nd ∧
      (∀ m : CubeIdx d, m.1 ≤ n → (nd.t m).card + 1 ≤ (pr.1.t m).card) ∧
      (∀ m : CubeIdx d, m.1 ≤ n → (nd.t m).card + 1 ≤ (pr.2.t m).card)} := by
  classical
  let Q := ellentuckNodeCube nd
  have hQ_not_null : ¬ StemNullIn StemOK Q Q := fun h ↦ by
    obtain ⟨C', hC', hdisjQ⟩ := h nd.t nd.C nd.ht_ok nd.htC Subset.rfl
    obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet (nd.t m) (C' m)).Nonempty :=
      Set.univ_pi_nonempty_iff.mpr fun m ↦
        ellentuckSet_nonempty_of_finsetLtInfSub ((nd.htC m).mono_right (hC' m))
    exact Set.disjoint_left.mp hdisjQ hX
      (Set.pi_mono (fun m _ ↦ ellentuckSet_mono_right (nd.t m) (hC' m)) hX)
  have hex_split :=
    exists_disjoint_not_null_of_injective_nat_bool hdisj nd.hcov
      (fun _ _ h ↦ Subtype.ext (hemb h)) hQ_not_null
      (fun _ D _ _ _ ↦ ⟨D, fun _ ↦ Subset.rfl, disjoint_bot_right⟩)
      (fun _ _ hsub hE u D hu_ok huD hDQ ↦
        let ⟨D', hD', hd⟩ := hE u D hu_ok huD hDQ; ⟨D', hD', hd.mono_right hsub⟩)
      (fun E hE u D hu_ok huD hsub ↦
        exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport u D huD
          fun k t C ht_fs htC hsub' ↦ hE k t C (hStem_fs u t hu_ok ht_fs) htC (hsub'.trans hsub))
      (fun i _ u D hu_ok huD hDQ ↦ hNull i u D hu_ok huD (hDQ.trans nd.hsubP₀))
  let J₀ := hex_split.choose; let J₁ := hex_split.choose_spec.choose
  have hsp := hex_split.choose_spec.choose_spec
  have hex_branch : ∀ Jb : Set I, ¬ StemNullIn StemOK Q (⋃ i ∈ Jb, A i) →
      ∃ nd' : EllentuckTreeNode A StemOK P₀, nd'.J = Jb ∧ ellentuckNodeCube nd' ⊆ Q ∧
        (∀ m : CubeIdx d, m.1 ≤ n → (nd.t m).card + 1 ≤ (nd'.t m).card) := by
    intro Jb hnot
    rw [StemNullIn] at hnot; push Not at hnot
    obtain ⟨u, D, hu_ok, huD, huQ, hno⟩ := hnot
    obtain ⟨D', hD'D, hsubA | hdisjA⟩ := hadd Jb u D hu_ok huD (huQ.trans nd.hsubP₀)
    swap; · exact False.elim (hno D' hD'D hdisjA)
    let t' m := if m.1 ≤ n then insert (D' m).min (u m) else u m
    let C' m := if m.1 ≤ n then (D' m).dropUpTo (D' m).min else D' m
    have huD' : ∀ m, FinsetLtInfSub (u m) (D' m) := fun m ↦ (huD m).mono_right (hD'D m)
    have ht'C' : ∀ m, FinsetLtInfSub (t' m) (C' m) := fun m ↦ by
      dsimp only [t', C']; split_ifs
      · exact (ellentuckSet_insert_min_dropUpTo_subset (huD' m)).1
      · exact huD' m
    have hsub_u : (Set.univ.pi fun m ↦ ellentuckSet (t' m) (C' m)) ⊆
        Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m) := fun X hX m _ ↦ by
      have hm := hX m (mem_univ m); dsimp only [t', C'] at hm; split_ifs at hm
      · exact (ellentuckSet_insert_min_dropUpTo_subset (huD' m)).2 hm
      · exact hm
    have hsub_D : (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ Q :=
      (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (u m) (hD'D m)).trans huQ
    refine ⟨⟨Jb, t', C', hStem_ins u n D' hu_ok, ht'C', (hsub_u.trans hsub_D).trans nd.hsubP₀,
      hsub_u.trans hsubA⟩, rfl, hsub_u.trans hsub_D, fun m hmn ↦ ?_⟩
    have hsub_nd := (ellentuckCube_subset_info nd.htC huD' hsub_D m).1
    have hnotMem : (D' m).min ∉ u m := fun hmem ↦ (lt_irrefl _) (huD' m _ hmem _ (D' m).min_mem)
    have hcard_ins : (t' m).card = (u m).card + 1 := by
      simp [t', hmn, Finset.card_insert_of_notMem hnotMem]
    have hcard_le : (nd.t m).card ≤ (u m).card := Finset.card_le_card hsub_nd
    change (nd.t m).card + 1 ≤ (t' m).card; omega
  let b₀ := hex_branch J₀ hsp.2.2.2.1; let b₁ := hex_branch J₁ hsp.2.2.2.2
  refine ⟨(b₀.choose, b₁.choose), ?_, b₀.choose_spec.2.1, b₁.choose_spec.2.1,
    b₀.choose_spec.2.2, b₁.choose_spec.2.2⟩
  rw [b₀.choose_spec.1, b₁.choose_spec.1]; exact hsp.1

private noncomputable def ellentuckTreeAt {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} {StemOK : (CubeIdx d → Finset ℕ) → Prop}
    {P₀ : Set (CubeIdx d → InfSubNat)}
    (split : ∀ n : ℕ, ∀ nd : EllentuckTreeNode A StemOK P₀,
      {pr : EllentuckTreeNode A StemOK P₀ × EllentuckTreeNode A StemOK P₀ //
        Disjoint pr.1.J pr.2.J ∧ ellentuckNodeCube pr.1 ⊆ ellentuckNodeCube nd ∧
        ellentuckNodeCube pr.2 ⊆ ellentuckNodeCube nd ∧
        (∀ m : CubeIdx d, m.1 ≤ n → (nd.t m).card + 1 ≤ (pr.1.t m).card) ∧
        (∀ m : CubeIdx d, m.1 ≤ n → (nd.t m).card + 1 ≤ (pr.2.t m).card)})
    (root : EllentuckTreeNode A StemOK P₀) :
    ∀ n : ℕ, (Fin n → Bool) → EllentuckTreeNode A StemOK P₀
  | 0, _ => root
  | n + 1, w =>
    let pair := (split n (ellentuckTreeAt split root n (fun i : Fin n ↦ w i.castSucc))).1
    if w (Fin.last n) = false then pair.1 else pair.2

private theorem card_inter_ellentuckCube_eq_continuum_of_stem {d : ℕ∞} {I : Type*}
    {StemOK : (CubeIdx d → Finset ℕ) → Prop}
    (hStem_ins : ∀ u n (D : CubeIdx d → InfSubNat), StemOK u →
      StemOK (fun m ↦ if m.1 ≤ n then insert (D m).min (u m) else u m))
    (hStem_fs : ∀ u t, StemOK u →
      (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = u m) → StemOK t)
    {P₀ : Set (CubeIdx d → InfSubNat)} {A : I → Set (CubeIdx d → InfSubNat)}
    (hdisj : Pairwise (Disjoint on A)) (hNull : ∀ i : I, StemNullIn StemOK P₀ (A i))
    (hadd : ∀ (J : Set I) (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
      StemOK u → (∀ m, FinsetLtInfSub (u m) (D m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ →
      ∃ D' : CubeIdx d → InfSubNat, (∀ m, (D' m : Set ℕ) ⊆ D m) ∧
        ((Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ ⋃ i ∈ J, A i ∨
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) (⋃ i ∈ J, A i)))
    {s : CubeIdx d → Finset ℕ} {B : CubeIdx d → InfSubNat}
    (hs_ok : StemOK s) (hsB : ∀ m, FinsetLtInfSub (s m) (B m))
    (hsubP₀ : (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ P₀)
    (hcov : (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)).Nonempty} = 𝔠 := by
  classical
  let V : Set (CubeIdx d → InfSubNat) := Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)
  obtain ⟨emb, hemb⟩ := exists_injective_nat_bool_ellentuck d
  have hle : #{i : I // (A i ∩ V).Nonempty} ≤ 𝔠 := by
    let f : {i : I // (A i ∩ V).Nonempty} → (ℕ → Bool) := fun i ↦ emb i.2.some
    have hf_inj : Injective f := fun i₁ i₂ hEq ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hdisj fun h ↦ hne (Subtype.ext h))
        i₁.2.some_mem.1 ((hemb hEq) ▸ i₂.2.some_mem.1)
    simpa [mk_nat_bool_eq_continuum] using Cardinal.lift_mk_le'.mpr ⟨⟨f, hf_inj⟩⟩
  have hge : 𝔠 ≤ #{i : I // (A i ∩ V).Nonempty} := by
    let root : EllentuckTreeNode A StemOK P₀ :=
      ⟨Set.univ, s, B, hs_ok, hsB, hsubP₀, by simpa [V] using hcov⟩
    let sp := ellentuckTreeSplit hStem_ins hStem_fs hdisj hNull hadd hemb
    let node := ellentuckTreeAt sp root
    have hQ_step : ∀ (n : ℕ) (w : Fin (n + 1) → Bool),
        ellentuckNodeCube (node (n + 1) w) ⊆
          ellentuckNodeCube (node n (fun i : Fin n ↦ w i.castSucc)) := fun n w ↦ by
      dsimp [node, ellentuckTreeAt]; split_ifs
      · exact (sp n _).2.2.1
      · exact (sp n _).2.2.2.1
    have hcard_step : ∀ (n : ℕ) (w : Fin (n + 1) → Bool) (m : CubeIdx d), m.1 ≤ n →
        ((node n (fun i : Fin n ↦ w i.castSucc)).t m).card + 1 ≤
          ((node (n + 1) w).t m).card := fun n w m hm ↦ by
      dsimp [node, ellentuckTreeAt]; split_ifs
      · exact (sp n _).2.2.2.2.1 m hm
      · exact (sp n _).2.2.2.2.2 m hm
    have hJ_disj : ∀ (n : ℕ) (w : Fin n → Bool),
        Disjoint (node (n + 1) (Fin.snoc w false)).J
          (node (n + 1) (Fin.snoc w true)).J := fun n w ↦ by
      have hcf : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ Bool) w false i.castSucc) = w :=
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) false w i
      have hct : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ Bool) w true i.castSucc) = w :=
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) true w i
      dsimp [node, ellentuckTreeAt]; rw [hcf, hct, Fin.snoc_last, Fin.snoc_last]
      simp only [↓reduceIte, Bool.true_eq_false]; exact (sp n (node n w)).2.1
    have hQ_anti : ∀ (z : ℕ → Bool) {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
        ellentuckNodeCube (node n₂ (fun i : Fin n₂ ↦ z i.1)) ⊆
          ellentuckNodeCube (node n₁ (fun i : Fin n₁ ↦ z i.1)) := fun z n₁ n₂ hle ↦ by
      induction hle with
      | refl => exact Subset.rfl
      | step _ ih => exact Subset.trans (hQ_step _ (fun i : Fin (_ + 1) ↦ z i.1)) ih
    have hY_inf : ∀ (z : ℕ → Bool) (m : CubeIdx d),
        (⋃ n : ℕ, ((node n (fun i : Fin n ↦ z i.1)).t m : Set ℕ)).Infinite := by
      intro z m hfin
      let k : ℕ := hfin.toFinset.card + 1
      have hcard_ge : ∀ n : ℕ, n - m.1 ≤ ((node n (fun i : Fin n ↦ z i.1)).t m).card := fun n ↦ by
        induction n with
        | zero => rw [Nat.zero_sub]; exact Nat.zero_le _
        | succ n ih =>
          by_cases hmn : m.1 ≤ n
          · have hst := hcard_step n (fun i : Fin (n + 1) ↦ z i.1) m hmn
            change ((node n (fun i : Fin n ↦ z i.1)).t m).card + 1 ≤ _ at hst; omega
          · rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.zero_le _
      have hsub : (node (m.1 + k) (fun i : Fin (m.1 + k) ↦ z i.1)).t m ⊆ hfin.toFinset :=
        fun x hx ↦ hfin.mem_toFinset.mpr (mem_iUnion.mpr ⟨m.1 + k, hx⟩)
      have hle_fin := Finset.card_le_card hsub; have hge_k := hcard_ge (m.1 + k); omega
    let Y : (ℕ → Bool) → (CubeIdx d → InfSubNat) := fun z m ↦
      ⟨⋃ n : ℕ, ((node n (fun i : Fin n ↦ z i.1)).t m : Set ℕ), hY_inf z m⟩
    have hY_mem : ∀ (z : ℕ → Bool) (n : ℕ),
        Y z ∈ ellentuckNodeCube (node n (fun i : Fin n ↦ z i.1)) := fun z n m _ ↦ by
      rw [mem_ellentuckSet_iff_max_lt_min ((node n _).htC m)]
      have hinfo_le : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
          (node n₁ (fun i : Fin n₁ ↦ z i.1)).t m ⊆ (node n₂ (fun i : Fin n₂ ↦ z i.1)).t m ∧
          (((node n₂ (fun i : Fin n₂ ↦ z i.1)).t m \
            (node n₁ (fun i : Fin n₁ ↦ z i.1)).t m : Finset ℕ) : Set ℕ) ⊆
              (node n₁ (fun i : Fin n₁ ↦ z i.1)).C m := fun hle ↦
        ellentuckCube_subset_info ((node _ _).htC) ((node _ _).htC) (hQ_anti z hle) m
      refine ⟨subset_iUnion (fun k ↦ ((node k (fun i : Fin k ↦ z i.1)).t m : Set ℕ)) n,
        fun x hx ↦ ?_, fun a ha b ⟨hb, hbn⟩ ↦ ?_⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        rcases le_total j n with hjn | hnj
        · exact Or.inr ((hinfo_le hjn).1 hj)
        · by_cases hxn : x ∈ (node n (fun i : Fin n ↦ z i.1)).t m
          · exact Or.inr hxn
          · exact Or.inl ((hinfo_le hnj).2 (Finset.mem_sdiff.mpr ⟨hj, hxn⟩))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hb
        have hnj : n ≤ j := le_of_not_ge fun hjn ↦ hbn ((hinfo_le hjn).1 hj)
        exact (node n _).htC m a ha b ((hinfo_le hnj).2 (Finset.mem_sdiff.mpr ⟨hj, hbn⟩))
    have hY_in_V : ∀ z : ℕ → Bool, Y z ∈ V := fun z ↦ hY_mem z 0
    choose idx hidx using fun z : ℕ → Bool ↦ mem_iUnion.mp (hcov (hY_in_V z))
    have hidx_mem_J : ∀ (z : ℕ → Bool) (n : ℕ),
        idx z ∈ (node n (fun i : Fin n ↦ z i.1)).J := fun z n ↦ by
      obtain ⟨j, hjJ, hyj⟩ := mem_iUnion₂.mp ((node n (fun i : Fin n ↦ z i.1)).hcov (hY_mem z n))
      exact (by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) (hidx z) hyj : idx z = j) ▸ hjJ
    have hidx_inj : Injective idx := fun z₁ z₂ hEq ↦ by_contra fun hne ↦ by
      have hdiff : ∃ n : ℕ, z₁ n ≠ z₂ n := not_forall.mp (hne ∘ funext)
      let n : ℕ := Nat.find hdiff
      have hn_lt : ∀ k < n, z₁ k = z₂ k := fun k hk ↦ by_contra (Nat.find_min hdiff hk)
      let w : Fin n → Bool := fun k ↦ z₁ k.1
      have hsnoc : ∀ (z : ℕ → Bool), (∀ k < n, z k = z₁ k) →
          (fun i : Fin (n + 1) ↦ z i.1) = Fin.snoc w (z n) := fun z hz ↦ by
        ext ⟨i, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · simpa [w, hz i hi'] using
            (Fin.snoc_castSucc (α := fun _ ↦ Bool) (z n) w ⟨i, hi'⟩).symm
        · exact (Fin.snoc_last (α := fun _ ↦ Bool) (z n) w).symm
      have h1 := hidx_mem_J z₁ (n + 1); have h2 := hidx_mem_J z₂ (n + 1)
      rw [hsnoc z₁ (fun _ _ ↦ rfl), hEq] at h1
      rw [hsnoc z₂ fun k hk ↦ (hn_lt k hk).symm] at h2
      cases hb1 : z₁ n <;> cases hb2 : z₂ n
      · exact Nat.find_spec hdiff (hb1.trans hb2.symm)
      · rw [hb1] at h1; rw [hb2] at h2; exact Set.disjoint_left.mp (hJ_disj n w) h1 h2
      · rw [hb1] at h1; rw [hb2] at h2; exact Set.disjoint_left.mp (hJ_disj n w) h2 h1
      · exact Nat.find_spec hdiff (hb1.trans hb2.symm)
    simpa [mk_nat_bool_eq_continuum] using Cardinal.lift_mk_le'.mpr
      ⟨⟨(fun z ↦ ⟨idx z, ⟨Y z, hidx z, hY_in_V z⟩⟩ : (ℕ → Bool) → {i : I // (A i ∩ V).Nonempty}),
        fun _ _ h ↦ hidx_inj (congrArg Subtype.val h)⟩⟩
  exact le_antisymm hle hge

/-- If a pairwise disjoint, stem-preserving $(r^d)$-additive family of stem-preserving
$(r^d_0)$-null sets covers an Ellentuck $d$-cube $V = \prod_{m < d} (s_m, B_m)^\omega$, then
exactly $\mathfrak{c}$-many members of the family meet $V$. -/
theorem card_inter_ellentuckCube_eq_continuum_of_disjoint_r_additive {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsStemMarczewskiRNull (A i)) (hadd : IsStemMarczewskiRAdditive A)
    {s : CubeIdx d → Finset ℕ} {B : CubeIdx d → InfSubNat}
    (hsB : ∀ m, FinsetLtInfSub (s m) (B m))
    (hcov : (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)).Nonempty} = 𝔠 :=
  card_inter_ellentuckCube_eq_continuum_of_stem
    (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial) hdisj
    (fun i u D _ huD _ ↦ (isStemMarczewskiRNull_iff.mp (hNull i)) u D huD)
    (fun J u D _ huD _ ↦
      (isStemMarczewskiR_iff.mp ((isStemMarczewskiRAdditive_iff.mp hadd) J)) u D huD)
    trivial hsB (subset_univ _) hcov

private lemma isFiniteSupportStem_insert {d : ℕ∞} (u : CubeIdx d → Finset ℕ) (n : ℕ)
    (D : CubeIdx d → InfSubNat) (hu : IsFiniteSupportStem u) :
    IsFiniteSupportStem (fun m ↦ if m.1 ≤ n then insert (D m).min (u m) else u m) := by
  rcases hu with ⟨M, hM⟩
  refine ⟨max M (n + 1), fun m hm ↦ ?_⟩
  have hgt : ¬ m.1 ≤ n := by omega
  simp [hgt, hM m (le_trans (le_max_left M (n + 1)) hm)]

private lemma isFiniteSupportStem_of_agree {d : ℕ∞} (u t : CubeIdx d → Finset ℕ)
    (hu : IsFiniteSupportStem u) (ht : ∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = u m) :
    IsFiniteSupportStem t := by
  rcases hu with ⟨M, hM⟩
  rcases ht with ⟨N, hN⟩
  refine ⟨max M N, fun m hm ↦ ?_⟩
  rw [hN m (le_trans (le_max_right M N) hm), hM m (le_trans (le_max_left M N) hm)]

private lemma isMarczewskiBurstinNull_finStems_iUnion {d : ℕ∞} {I : Type*}
    {P₀ : Set (CubeIdx d → InfSubNat)} {A : I → Set (CubeIdx d → InfSubNat)}
    (hdisj : Pairwise (Disjoint on A)) (hNull : ∀ i : I, StemNullIn IsFiniteSupportStem P₀ (A i))
    (hadd : ∀ (J : Set I) (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
      IsFiniteSupportStem u → (∀ m, FinsetLtInfSub (u m) (D m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ →
      ∃ D' : CubeIdx d → InfSubNat, (∀ m, (D' m : Set ℕ) ⊆ D m) ∧
        ((Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ ⋃ i ∈ J, A i ∨
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) (⋃ i ∈ J, A i))) :
    IsMarczewskiBurstinNull
      {Q : Set (CubeIdx d → InfSubNat) | ∃ (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
        IsFiniteSupportStem u ∧ (∀ m, FinsetLtInfSub (u m) (D m)) ∧
        (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ ∧
        Q = Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)} (⋃ i : I, A i) := by
  let ℱ' : Set (Set (CubeIdx d → InfSubNat)) :=
    {Q | ∃ (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
      IsFiniteSupportStem u ∧ (∀ m, FinsetLtInfSub (u m) (D m)) ∧
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ ∧
      Q = Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)}
  refine isMarczewskiBurstinNull_iUnion_of_secondCountable_isClosed (ℱ' := ℱ') ?_ hdisj ?_ ?_
  · rintro _ ⟨u, D, -, -, -, rfl⟩
    exact isClosed_ellentuckCube u D
  · rw [isBurstinAdditive_iff]
    intro J
    rw [isMarczewskiBurstin_iff_subset_or_disjoint]
    rintro _ ⟨u, D, hu_ok, huD, huP₀, rfl⟩
    obtain ⟨D', hD'D, hsub⟩ := hadd J u D hu_ok huD huP₀
    have huD' : ∀ m, FinsetLtInfSub (u m) (D' m) := fun m ↦ (huD m).mono_right (hD'D m)
    have hsub' : (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆
        Set.univ.pi fun m ↦ ellentuckSet (u m) (D m) :=
      Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (u m) (hD'D m)
    exact ⟨Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m),
      ⟨u, D', hu_ok, huD', hsub'.trans huP₀, rfl⟩, hsub', hsub⟩
  · rintro _ ⟨u, D, hu_ok, huD, huP₀, rfl⟩ hQ_cov
    exact card_inter_ellentuckCube_eq_continuum_of_stem isFiniteSupportStem_insert
      isFiniteSupportStem_of_agree hdisj hNull hadd hu_ok huD huP₀ hQ_cov

/-- **Bernstein union theorem for stem-preserving $(r^d)$**: the union of any pairwise disjoint
stem-preserving $(r^d)$-additive family of stem-preserving $(r^d_0)$-null sets is
`IsStemMarczewskiRNull`. -/
theorem isStemMarczewskiRNull_iUnion_of_disjoint_r_additive {d : ℕ∞} {I : Type*}
    {A : I → Set (CubeIdx d → InfSubNat)} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsStemMarczewskiRNull (A i)) (hadd : IsStemMarczewskiRAdditive A) :
    IsStemMarczewskiRNull (⋃ i : I, A i) := by
  classical
  by_contra hnot
  rw [isStemMarczewskiRNull_iff] at hnot; push Not at hnot
  obtain ⟨s, B, hsB, hnotdisj⟩ := hnot
  have hmeas : IsStemMarczewskiR (⋃ i : I, A i) := by
    simpa using (isStemMarczewskiRAdditive_iff.mp hadd) Set.univ
  obtain ⟨B₀, hB₀B, hV_sub | hV_disj⟩ := (isStemMarczewskiR_iff.mp hmeas) s B hsB
  swap; · exact hnotdisj B₀ hB₀B hV_disj
  let V : Set (CubeIdx d → InfSubNat) := Set.univ.pi fun m ↦ ellentuckSet (s m) (B₀ m)
  let ℱ' : Set (Set (CubeIdx d → InfSubNat)) := {Q ∈ stemEllentuckCubes d s | Q ⊆ V}
  have hℱ'_null : IsMarczewskiBurstinNull ℱ' (⋃ i : I, A i) :=
    isMarczewskiBurstinNull_iUnion_of_secondCountable_isClosed (ℱ' := ℱ')
      (by rintro _ ⟨⟨C, _, rfl⟩, _⟩; exact isClosed_ellentuckCube s C) hdisj
      ((isBurstinAdditive_stemEllentuckCubes hadd s).subcubes V)
      (by rintro _ ⟨⟨C, hsC, rfl⟩, _⟩ hQ_cov
          exact card_inter_ellentuckCube_eq_continuum_of_disjoint_r_additive
            hdisj hNull hadd hsC hQ_cov)
  have hV_mem : V ∈ ℱ' := ⟨⟨B₀, fun m ↦ (hsB m).mono_right (hB₀B m), rfl⟩, Subset.rfl⟩
  obtain ⟨Q, ⟨⟨C, hsC, rfl⟩, hQV⟩, _, hQ_disj⟩ :=
    (isMarczewskiBurstinNull_iff_disjoint.mp hℱ'_null) V hV_mem
  obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet (s m) (C m)).Nonempty :=
    Set.univ_pi_nonempty_iff.mpr fun m ↦ ellentuckSet_nonempty_of_finsetLtInfSub (hsC m)
  exact Set.disjoint_left.mp hQ_disj hX (hV_sub (hQV hX))

/-- For $d \le 1$, any pairwise disjoint $(r^d)$-additive family of $(r^d_0)$-null sets has
$(r^d_0)$-null union. -/
theorem isMarczewskiRNull_iUnion_of_disjoint_r_additive_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {I : Type*} {A : I → Set (CubeIdx d → InfSubNat)} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiRNull (A i)) (hadd : IsMarczewskiRAdditive A) :
    IsMarczewskiRNull (⋃ i : I, A i) :=
  (isStemMarczewskiRNull_iff_of_le_one hd).mp <|
    isStemMarczewskiRNull_iUnion_of_disjoint_r_additive hdisj
      (fun i ↦ (isStemMarczewskiRNull_iff_of_le_one hd).mpr (hNull i))
      (isStemMarczewskiRAdditive_iff.mpr fun J ↦
        (isStemMarczewskiR_iff_of_le_one hd).mpr ((isMarczewskiRAdditive_iff.mp hadd) J))

end EllentuckDisjointAdditive

section EllentuckContinuityReduction

private def IsStemMarczewskiRMeasurableOnEmptyCube {d : ℕ∞} {Y : Type*} [TopologicalSpace Y]
    (A : CubeIdx d → InfSubNat) (g : (CubeIdx d → InfSubNat) → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → ∀ (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
    (∀ m, FinsetLtInfSub (t m) (C m)) →
    (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
      (Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) →
    ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
      ((Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆ g ⁻¹' U ∨
        Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (g ⁻¹' U))

private lemma isStemMarczewskiRMeasurableOnEmptyCube_mono {d : ℕ∞} {Y : Type*}
    [TopologicalSpace Y] {A B : CubeIdx d → InfSubNat} (hBA : ∀ m, (B m : Set ℕ) ⊆ A m)
    {g : (CubeIdx d → InfSubNat) → Y} (hg : IsStemMarczewskiRMeasurableOnEmptyCube A g) :
    IsStemMarczewskiRMeasurableOnEmptyCube B g := by
  intro U hU t C htC hsub
  refine hg U hU t C htC (hsub.trans (Set.pi_mono fun m _ ↦ ?_))
  simpa only [ellentuckSet_empty] using infSubCube_mono (hBA m)

private lemma isStemMarczewskiRMeasurableOnEmptyCube_comp_stemTranslate {d : ℕ∞} {Y : Type*}
    [TopologicalSpace Y] {f : (CubeIdx d → InfSubNat) → Y} (hf : IsStemMarczewskiRMeasurable f)
    {s : CubeIdx d → Finset ℕ} {A : CubeIdx d → InfSubNat}
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) :
    IsStemMarczewskiRMeasurableOnEmptyCube A (f ∘ ellentuckStemTranslate s) := by
  intro U hU t C htC hsub
  have hsubA : ∀ m, (t m : Set ℕ) ⊆ A m ∧ (C m : Set ℕ) ⊆ A m := fun m ↦ by
    let Z : CubeIdx d → InfSubNat := fun k ↦ InfSubNat.appendFinset (t k) (C k)
    have hZ : Z ∈ Set.univ.pi fun k ↦ ellentuckSet (t k) (C k) :=
      fun k _ ↦ appendFinset_mem_ellentuckSet (htC k)
    have hm := hsub hZ m (mem_univ m)
    dsimp only at hm
    rw [ellentuckSet_empty, mem_infSubCube_iff] at hm
    have hZ_eq : (Z m : Set ℕ) = (t m : Set ℕ) ∪ C m := InfSubNat.coe_appendFinset (t m) (C m)
    rw [hZ_eq] at hm
    exact ⟨subset_union_left.trans hm, subset_union_right.trans hm⟩
  have hstC : ∀ m, FinsetLtInfSub (s m ∪ t m) (C m) := fun m ↦
    FinsetLtInfSub.union_iff.mpr ⟨(hsA m).mono_right (hsubA m).2, htC m⟩
  obtain ⟨C', hC', hres⟩ := (isStemMarczewskiR_iff.mp ((isStemMarczewskiRMeasurable_iff.mp hf)
    U hU)) (fun m ↦ s m ∪ t m) C hstC
  have hsub' : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆
      (Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) :=
    (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC' m)).trans hsub
  have himg := image_ellentuckStemTranslate_pi hsA (fun m ↦ (htC m).mono_right (hC' m)) hsub'
  refine ⟨C', hC', ?_⟩
  rcases hres with hsub_f | hdisj_f
  · left
    intro X hX
    exact hsub_f (himg ▸ ⟨X, hX, rfl⟩)
  · right
    refine Set.disjoint_left.mpr fun X hX hXpre ↦ ?_
    exact Set.disjoint_left.mp hdisj_f (himg ▸ ⟨X, hX, rfl⟩) hXpre

private lemma exists_ellentuck_refine_ball_of_list_on {d : ℕ∞} {Y : Type*} [PseudoMetricSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} {P₀ : Set (CubeIdx d → InfSubNat)} (r : ℝ)
    (hball : ∀ (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆ P₀ → ∀ z : Y,
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        ((Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆ f ⁻¹' Metric.ball z r ∨
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (f ⁻¹' Metric.ball z r)))
    (t : CubeIdx d → Finset ℕ) (l : List Y) (C : CubeIdx d → InfSubNat)
    (htC : ∀ m, FinsetLtInfSub (t m) (C m))
    (htP₀ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆ P₀)
    (hcov : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
      f ⁻¹' (⋃ z ∈ l, Metric.ball z r)) :
    ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
      ∃ z ∈ l, (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆ f ⁻¹' Metric.ball z r := by
  induction l generalizing C with
  | nil =>
    obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)).Nonempty :=
      Set.univ_pi_nonempty_iff.mpr fun m ↦ ellentuckSet_nonempty_of_finsetLtInfSub (htC m)
    have hmem := hcov hX; simp at hmem
  | cons z₀ l ih =>
    obtain ⟨C₁, hC₁, hsub | hdisj⟩ := hball t C htC htP₀ z₀
    · exact ⟨C₁, hC₁, z₀, List.mem_cons_self, hsub⟩
    · have htC₁ : ∀ m, FinsetLtInfSub (t m) (C₁ m) := fun m ↦ (htC m).mono_right (hC₁ m)
      have hpi₁ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C₁ m)) ⊆
          (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) :=
        Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC₁ m)
      have hcov₁ : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C₁ m)) ⊆
          f ⁻¹' (⋃ z ∈ l, Metric.ball z r) := fun X hX ↦ by
        have hfx := hcov (hpi₁ hX)
        simp only [mem_preimage, mem_iUnion, exists_prop, List.mem_cons] at hfx ⊢
        rcases hfx with ⟨z, rfl | hzl, hfz⟩
        · exact False.elim (Set.disjoint_left.mp hdisj hX hfz)
        · exact ⟨z, hzl, hfz⟩
      obtain ⟨C₂, hC₂, z, hzl, hsub₂⟩ := ih C₁ htC₁ (hpi₁.trans htP₀) hcov₁
      exact ⟨C₂, fun m ↦ (hC₂ m).trans (hC₁ m), z, List.mem_cons_of_mem z₀ hzl, hsub₂⟩

private lemma exists_ellentuckCube_on_subset_continuousOn_of_compactSpace {d : ℕ∞}
    {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y] {f : (CubeIdx d → InfSubNat) → Y}
    (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat)
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m))
    (hf_open : ∀ U : Set Y, IsOpen U →
      ∀ (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet (s m) (A m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        ((Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆ f ⁻¹' U ∨
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (f ⁻¹' U))) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
      ContinuousOn f (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) := by
  classical
  let r : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp [r]; positivity
  choose T hT using fun n : ℕ ↦
    isCompact_univ.elim_finite_subcover (fun z : Y ↦ Metric.ball z (r n))
      (fun _ ↦ Metric.isOpen_ball) fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hr_pos n)⟩
  obtain ⟨B, hBA, hcov⟩ := ellentuckCube_fusion s A hsA
    (Φ := fun n U ↦ ∃ z ∈ T n, U ⊆ f ⁻¹' Metric.ball z (r n))
    (fun _ _ _ hVU ⟨z, hzT, hzU⟩ ↦ ⟨z, hzT, hVU.trans hzU⟩) fun n t C htC hsub ↦ by
      obtain ⟨C', hC', z, hzl, hsub'⟩ := exists_ellentuck_refine_ball_of_list_on (r n)
        (fun t' C' ht'C' hsub' z ↦ hf_open _ Metric.isOpen_ball t' C' ht'C' hsub')
        t (T n).toList C htC hsub fun X _ ↦ by
          simpa [Finset.mem_toList] using hT n (mem_univ (f X))
      exact ⟨C', hC', z, Finset.mem_toList.mp hzl, hsub'⟩
  refine ⟨B, hBA, continuousOn_iff_continuous_domRestrict.mpr
    (continuous_iff_continuousAt.mpr ?_)⟩
  rintro ⟨X, hX⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨ι, _, U, hU, hdisj, hQcov⟩ := hcov n
  obtain ⟨i, O, hO_open, hXO, hQO⟩ :=
    exists_isOpen_inter_subset_of_finite_disjoint_isClosed_cover
      (fun j ↦ (hU j).2.2.1) hdisj hQcov hX
  obtain ⟨z, -, hUi⟩ := (hU i).2.2.2
  have hX_ball : f X ∈ Metric.ball z (r n) := hUi (hQO ⟨hX, hXO⟩)
  refine Filter.eventually_of_mem ((hO_open.preimage continuous_subtype_val).mem_nhds hXO) ?_
  rintro ⟨X', hX'⟩ hX'O
  have hX'_ball : f X' ∈ Metric.ball z (r n) := hUi (hQO ⟨hX', hX'O⟩)
  rw [Metric.mem_ball] at hX_ball hX'_ball
  calc
    dist (f X') (f X) ≤ dist (f X') z + dist z (f X) := dist_triangle _ _ _
    _ < r n + r n := add_lt_add hX'_ball (dist_comm (f X) z ▸ hX_ball)
    _ = 1 / ((n : ℝ) + 1) := by
      dsimp [r]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
    _ < ε := hn

/-- **Compact metric stem-preserving Ellentuck $d$-cube reduction**: if
$f : ([\omega]^\omega)^d \to Y$ is stem-preserving $(r^d)$-measurable into a compact pseudometric
space $Y$, then every Ellentuck $d$-cube $\prod_{m < d} (s_m, A_m)^\omega$ ($s_m < A_m$) contains
an Ellentuck subcube $\prod_{m < d} (s_m, B_m)^\omega$ ($B_m \subseteq A_m$) on which $f$ is
continuous in the Euclidean product topology. -/
theorem exists_ellentuckCube_subset_continuousOn_of_compactSpace {d : ℕ∞}
    {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} (hf : IsStemMarczewskiRMeasurable f)
    (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat)
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
      ContinuousOn f (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) :=
  exists_ellentuckCube_on_subset_continuousOn_of_compactSpace s A hsA
    fun U hU t C htC _ ↦ (isStemMarczewskiR_iff.mp ((isStemMarczewskiRMeasurable_iff.mp hf) U hU))
      t C htC

private def hilbertEmbed {Y : Type*} [PseudoMetricSpace Y] (D : ℕ → Y) (y : Y) :
    ℕ → unitInterval :=
  fun k ↦ ⟨min (dist y (D k)) 1, le_min dist_nonneg zero_le_one, min_le_right _ _⟩

private lemma isInducing_hilbertEmbed {Y : Type*} [PseudoMetricSpace Y] {D : ℕ → Y}
    (hD : DenseRange D) : IsInducing (hilbertEmbed D) := by
  have hcont : Continuous (hilbertEmbed D) := continuous_pi fun _ ↦
    ((continuous_id.dist continuous_const).min continuous_const).subtype_mk _
  rw [isInducing_iff_nhds]; intro y
  refine le_antisymm (hcont.tendsto y).le_comap ?_
  rw [Metric.nhds_basis_ball.ge_iff]; intro r hr
  let δ : ℝ := min (r / 3) (1 / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨k, hk⟩ := hD.mem_nhds (Metric.ball_mem_nhds y hδ)
  rw [Metric.mem_ball, dist_comm] at hk
  refine ⟨(fun z : ℕ → unitInterval ↦ z k) ⁻¹' Metric.ball (hilbertEmbed D y k) δ,
    (continuous_apply k).continuousAt (Metric.ball_mem_nhds _ hδ), fun y' hy' ↦ ?_⟩
  rw [Set.mem_preimage, Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy'
  have h1 : min (dist y' (D k)) 1 < 2 * δ := by
    have hlt : (hilbertEmbed D y' k : ℝ) - (hilbertEmbed D y k : ℝ) < δ := (abs_lt.mp hy').2
    have hyk : (hilbertEmbed D y k : ℝ) ≤ dist y (D k) := min_le_left _ _
    dsimp [hilbertEmbed] at hlt hyk; linarith [hk, hlt, hyk]
  have h2 : dist y' (D k) < 2 * δ :=
    (min_lt_iff.mp h1).resolve_right (by linarith [min_le_right (r / 3) (1 / 3)])
  rw [Metric.mem_ball]
  linarith [dist_comm (D k) y ▸ dist_triangle y' (D k) y, min_le_left (r / 3) (1 / 3)]

private lemma exists_ellentuckCube_empty_subset_separable_closed {d : ℕ∞}
    {Y : Type*} [PseudoMetricSpace Y] (A : CubeIdx d → InfSubNat)
    {g : (CubeIdx d → InfSubNat) → Y} (hg : IsStemMarczewskiRMeasurableOnEmptyCube A g) :
    ∃ (B : CubeIdx d → InfSubNat) (Y₀ : Set Y),
      (∀ m, (B m : Set ℕ) ⊆ A m) ∧ IsClosed Y₀ ∧ Y₀.Nonempty ∧
      TopologicalSpace.SeparableSpace Y₀ ∧
      (Set.univ.pi fun m ↦ ellentuckSet ∅ (B m)) ⊆ g ⁻¹' Y₀ := by
  classical
  have hε_pos : ∀ p : ℕ, (0 : ℝ≥0∞) < 1 / ((p : ℝ≥0∞) + 1) := fun p ↦
    ENNReal.div_pos one_ne_zero
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top p, ENNReal.one_ne_top⟩)
  choose ℱ hℱ_disc hℱ_prop hℱ_cov using fun p : ℕ ↦
    exists_sigmaDiscrete_open_cover_ediam_le (Y := Y) (hε_pos p)
  let PropAt (p : ℕ) (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat) : Prop :=
    (∃ k : ℕ, ∃ O ∈ ℱ p k, (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆ g ⁻¹' O) ∨
    (∀ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) →
      ∀ k : ℕ, ∀ O ∈ ℱ p k, ¬ (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆ g ⁻¹' O)
  have hProp_mono : ∀ p t {C₁ C₂ : CubeIdx d → InfSubNat},
      (∀ m, (C₂ m : Set ℕ) ⊆ C₁ m) → PropAt p t C₁ → PropAt p t C₂ := by
    intro p t C₁ C₂ hC₂ h1
    rcases h1 with ⟨k, O, hO, hsub⟩ | hno
    · exact Or.inl ⟨k, O, hO, (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC₂ m)).trans
        hsub⟩
    · exact Or.inr fun C' hC' k O hO ↦ hno C' (fun m ↦ (hC' m).trans (hC₂ m)) k O hO
  have hstage : ∀ (q : ℕ) (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧ ∀ p < q, PropAt p t C' := by
    intro q t C
    induction q generalizing C with
    | zero => exact ⟨C, fun _ ↦ Subset.rfl, fun p hp ↦ False.elim (Nat.not_lt_zero p hp)⟩
    | succ q ih =>
      obtain ⟨C₁, hC₁, hq⟩ := ih C
      by_cases hex : ∃ C₂ : CubeIdx d → InfSubNat, (∀ m, (C₂ m : Set ℕ) ⊆ C₁ m) ∧
          ∃ k : ℕ, ∃ O ∈ ℱ q k, (Set.univ.pi fun m ↦ ellentuckSet (t m) (C₂ m)) ⊆ g ⁻¹' O
      · obtain ⟨C₂, hC₂, k, O, hO, hsub₂⟩ := hex
        refine ⟨C₂, fun m ↦ (hC₂ m).trans (hC₁ m), fun p hp ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpq | rfl
        · exact hProp_mono p t hC₂ (hq p hpq)
        · exact Or.inl ⟨k, O, hO, hsub₂⟩
      · push Not at hex
        refine ⟨C₁, hC₁, fun p hp ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpq | rfl
        · exact hq p hpq
        · exact Or.inr hex
  obtain ⟨B₁, I, Cstar, hB₁_subA, hI_mono, hB₁_mem, hI_empty, hlt, hB₁_sub_stage, _, hΦ_stage⟩ :=
    ellentuckCube_fusion_empty_stagewise A (Φ := fun n t C ↦ ∀ p ≤ n, PropAt p t C)
      (fun n t _ _ hC h p hp ↦ hProp_mono p t hC (h p hp))
      fun n t C _ _ _ ↦ by
        obtain ⟨C', hC', hlt'⟩ := hstage (n + 1) t C
        exact ⟨C', hC', fun p hp ↦ hlt' p (Nat.lt_succ_of_le hp)⟩
  let Pair := Σ n : ℕ, ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I n m.1}
  have hPair_count : Countable Pair := by
    have : ∀ n : ℕ, Finite (∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I n m.1}) := by
      intro n
      let _ : Finite {m : CubeIdx d // m.1 < n} := (fintypeActiveLt d n).finite
      let _ : ∀ m : {m : CubeIdx d // m.1 < n}, Finite {t : Finset ℕ // t ⊆ I n m.1} := fun m ↦
        Finite.of_injective
          (fun t : {t : Finset ℕ // t ⊆ I n m.1} ↦
            (⟨t.1, Finset.mem_powerset.mpr t.2⟩ : ↥(I n m.1).powerset))
          fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(I n m.1).powerset ↦ x.1) h)
      exact inferInstance
    exact inferInstance
  have hPair_ne : ∀ p : Pair, (Set.univ.pi fun m ↦
      ellentuckSet (if hm : m.1 < p.1 then (p.2 ⟨m, hm⟩).1 else ∅) (Cstar p.1 m)).Nonempty :=
    fun p ↦ Set.univ_pi_nonempty_iff.mpr fun m ↦ by
      by_cases hm : m.1 < p.1
      · simp only [hm, ↓reduceDIte]
        exact ellentuckSet_nonempty_of_finsetLtInfSub ((hlt p.1 m).mono_left (p.2 ⟨m, hm⟩).2)
      · simp only [hm, ↓reduceDIte]
        exact ellentuckSet_nonempty ∅ (Cstar p.1 m)
  let X_of : Pair → (CubeIdx d → InfSubNat) := fun p ↦ (hPair_ne p).some
  let pt : Pair → Y := fun p ↦ g (X_of p)
  let S₀ : Set Y := Set.range pt
  let Y₀ : Set Y := closure S₀
  let p₀ : Pair := ⟨0, fun m ↦ False.elim (Nat.not_lt_zero m.1.1 m.2)⟩
  have hY₀_closed : IsClosed Y₀ := isClosed_closure
  have hY₀_ne : Y₀.Nonempty := ⟨pt p₀, subset_closure (mem_range_self p₀)⟩
  have hY₀_sep : TopologicalSpace.SeparableSpace Y₀ :=
    (Set.countable_range pt).isSeparable.closure.separableSpace
  obtain ⟨B₂, hB₂B₁, hsub | hdisj⟩ := hg Y₀ᶜ hY₀_closed.isOpen_compl (fun _ ↦ ∅) B₁
    (fun _ ↦ finsetLtInfSub_empty _)
    (Set.pi_mono fun m _ ↦ by simpa only [ellentuckSet_empty] using infSubCube_mono (hB₁_subA m))
  swap
  · refine ⟨B₂, Y₀, fun m ↦ (hB₂B₁ m).trans (hB₁_subA m), hY₀_closed, hY₀_ne, hY₀_sep, ?_⟩
    exact fun X hX ↦ by_contra fun hnot ↦ Set.disjoint_left.mp hdisj hX hnot
  exfalso
  let V : ℕ → Set Y := fun r ↦ {y : Y | 1 / ((r : ℝ) + 1) < Metric.infDist y Y₀}
  have hV_open : ∀ r : ℕ, IsOpen (V r) := fun r ↦
    isOpen_Ioi.preimage (Metric.continuous_infDist_pt Y₀)
  have hV_cov : (⋃ r : ℕ, V r) = Y₀ᶜ := by
    ext y
    simp only [mem_iUnion, mem_compl_iff, V, mem_ofPred_eq]
    refine ⟨fun ⟨r, hr⟩ hy ↦ ?_, fun hy ↦ ?_⟩
    · have h0 : Metric.infDist y Y₀ = 0 := (hY₀_closed.mem_iff_infDist_zero hY₀_ne).mp hy
      rw [h0] at hr
      exact absurd hr (not_lt.mpr (by positivity))
    · have hpos : 0 < Metric.infDist y Y₀ := lt_of_le_of_ne Metric.infDist_nonneg
        fun h0 ↦ hy ((hY₀_closed.mem_iff_infDist_zero hY₀_ne).mpr h0.symm)
      exact exists_nat_one_div_lt hpos
  have hex_r : ∃ r : ℕ, ∃ (u₁ : CubeIdx d → Finset ℕ) (D₁ : CubeIdx d → InfSubNat),
      IsFiniteSupportStem u₁ ∧ (∀ m, FinsetLtInfSub (u₁ m) (D₁ m)) ∧
      (Set.univ.pi fun m ↦ ellentuckSet (u₁ m) (D₁ m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) ∧
      (Set.univ.pi fun m ↦ ellentuckSet (u₁ m) (D₁ m)) ⊆ g ⁻¹' (V r) := by
    by_contra hno
    push Not at hno
    have havoid : ∀ r (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
        (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = ∅) →
        (∀ m, FinsetLtInfSub (t m) (C m)) →
        (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
          (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) →
        ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (g ⁻¹' (V r)) := by
      intro r t C ht_fs htC hsubC
      have hsubA : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
          (Set.univ.pi fun m ↦ ellentuckSet ∅ (A m)) :=
        hsubC.trans (Set.pi_mono fun m _ ↦ by
          simpa only [ellentuckSet_empty] using infSubCube_mono fun k hk ↦ hB₁_subA m (hB₂B₁ m hk))
      obtain ⟨C', hC', hsubV | hdisjV⟩ := hg (V r) (hV_open r) t C htC hsubA
      · exfalso
        have hsub' : (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆
            (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) :=
          (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (t m) (hC' m)).trans hsubC
        exact hno r t C' ht_fs (fun m ↦ (htC m).mono_right (hC' m)) hsub' hsubV
      · exact ⟨C', hC', hdisjV⟩
    obtain ⟨B₃, hB₃B₂, hdisj₃⟩ := exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport
      (fun _ ↦ ∅) B₂ (fun _ ↦ finsetLtInfSub_empty _) havoid
    obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₃ m)).Nonempty :=
      Set.univ_pi_nonempty_iff.mpr fun m ↦ ellentuckSet_nonempty ∅ (B₃ m)
    have hXB₂ : X ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m) :=
      Set.pi_mono (fun m _ ↦ ellentuckSet_mono_right ∅ (hB₃B₂ m)) hX
    have hgX : g X ∈ ⋃ r : ℕ, V r := by rw [hV_cov]; exact hsub hXB₂
    exact Set.disjoint_left.mp hdisj₃ hX (by rw [← preimage_iUnion]; exact hgX)
  obtain ⟨r, u₁, D₁, hu₁_fs, hu₁D₁, hu₁B₂, hu₁V⟩ := hex_r
  let P₀ : Set (CubeIdx d → InfSubNat) := Set.univ.pi fun m ↦ ellentuckSet (u₁ m) (D₁ m)
  have hP₀_B₁ : P₀ ⊆ Set.univ.pi fun m ↦ ellentuckSet ∅ (B₁ m) :=
    hu₁B₂.trans (Set.pi_mono fun m _ ↦ by
      simpa only [ellentuckSet_empty] using infSubCube_mono (hB₂B₁ m))
  have hP₀_A : P₀ ⊆ Set.univ.pi fun m ↦ ellentuckSet ∅ (A m) :=
    hP₀_B₁.trans (Set.pi_mono fun m _ ↦ by
      simpa only [ellentuckSet_empty] using infSubCube_mono (hB₁_subA m))
  have hex_fin : ∃ (k : ℕ) (O : Set Y) (_ : O ∈ ℱ r k)
      (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
      IsFiniteSupportStem u ∧ (∀ m, FinsetLtInfSub (u m) (D m)) ∧
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ ∧
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ g ⁻¹' O := by
    by_contra hno
    push Not at hno
    have hk_null : ∀ k : ℕ, StemNullIn IsFiniteSupportStem P₀ (g ⁻¹' (⋃₀ ℱ r k)) := by
      intro k
      let Ak : ↥(ℱ r k) → Set (CubeIdx d → InfSubNat) := fun O ↦ g ⁻¹' O.1
      have hAk_disj : Pairwise (Disjoint on Ak) := fun O₁ O₂ hne ↦
        ((hℱ_disc r k).pairwiseDisjoint O₁.2 O₂.2 fun h ↦ hne (Subtype.ext h)).preimage g
      have hAk_null : ∀ O : ↥(ℱ r k), StemNullIn IsFiniteSupportStem P₀ (Ak O) := by
        intro O u D hu_fs huD huP₀
        obtain ⟨D', hD'D, hsubO | hdisjO⟩ :=
          hg O.1 (hℱ_prop r k O.1 O.2).1 u D huD (huP₀.trans hP₀_A)
        · exfalso
          have hsub' : (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ P₀ :=
            (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (u m) (hD'D m)).trans huP₀
          exact hno k O.1 O.2 u D' hu_fs (fun m ↦ (huD m).mono_right (hD'D m)) hsub' hsubO
        · exact ⟨D', hD'D, hdisjO⟩
      have hAk_add : ∀ (J : Set ↥(ℱ r k)) (u : CubeIdx d → Finset ℕ) (D : CubeIdx d → InfSubNat),
          IsFiniteSupportStem u → (∀ m, FinsetLtInfSub (u m) (D m)) →
          (Set.univ.pi fun m ↦ ellentuckSet (u m) (D m)) ⊆ P₀ →
          ∃ D' : CubeIdx d → InfSubNat, (∀ m, (D' m : Set ℕ) ⊆ D m) ∧
            ((Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ ⋃ O ∈ J, Ak O ∨
              Disjoint (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) (⋃ O ∈ J, Ak O)) := by
        intro J u D _ huD huP₀
        have hEq : (⋃ O ∈ J, Ak O) = g ⁻¹' (⋃ O ∈ J, O.1) := by ext x; simp [Ak]
        rw [hEq]
        exact hg _ (isOpen_biUnion fun O _ ↦ (hℱ_prop r k O.1 O.2).1) u D huD (huP₀.trans hP₀_A)
      have hBurstin_null := isMarczewskiBurstinNull_finStems_iUnion hAk_disj hAk_null hAk_add
      have hUnion_eq : (⋃ O : ↥(ℱ r k), Ak O) = g ⁻¹' (⋃₀ ℱ r k) := by ext x; simp [Ak]
      rw [hUnion_eq] at hBurstin_null
      intro u D hu_fs huD huP₀
      have hsOpen : IsOpen (⋃₀ ℱ r k) := isOpen_sUnion fun O hO ↦ (hℱ_prop r k O hO).1
      obtain ⟨D', hD'D, hsubU | hdisjU⟩ := hg _ hsOpen u D huD (huP₀.trans hP₀_A)
      swap; · exact ⟨D', hD'D, hdisjU⟩
      exfalso
      have huD' : ∀ m, FinsetLtInfSub (u m) (D' m) := fun m ↦ (huD m).mono_right (hD'D m)
      have hsub' : (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆ P₀ :=
        (Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (u m) (hD'D m)).trans huP₀
      obtain ⟨Q, ⟨u', D'', _, hu''D'', _, rfl⟩, hQ_sub, hQ_disj⟩ :=
        (isMarczewskiBurstinNull_iff_disjoint.mp hBurstin_null)
          (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⟨u, D', hu_fs, huD', hsub', rfl⟩
      obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet (u' m) (D'' m)).Nonempty :=
        Set.univ_pi_nonempty_iff.mpr fun m ↦ ellentuckSet_nonempty_of_finsetLtInfSub (hu''D'' m)
      exact Set.disjoint_left.mp hQ_disj hX (hsubU (hQ_sub hX))
    have havoid_k : ∀ k (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
        (∃ N : ℕ, ∀ m : CubeIdx d, N ≤ m.1 → t m = u₁ m) →
        (∀ m, FinsetLtInfSub (t m) (C m)) →
        (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆ P₀ →
        ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) (g ⁻¹' (⋃₀ ℱ r k)) :=
      fun k t C ht_fs htC hsubC ↦
        hk_null k t C (isFiniteSupportStem_of_agree u₁ t hu₁_fs ht_fs) htC hsubC
    obtain ⟨Dstar, hDstarD₁, hdisjStar⟩ :=
      exists_ellentuckSet_pi_disjoint_iUnion_finiteSupport u₁ D₁ hu₁D₁ havoid_k
    obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet (u₁ m) (Dstar m)).Nonempty :=
      Set.univ_pi_nonempty_iff.mpr fun m ↦
        ellentuckSet_nonempty_of_finsetLtInfSub ((hu₁D₁ m).mono_right (hDstarD₁ m))
    have hEq_univ : (⋃ k : ℕ, g ⁻¹' (⋃₀ ℱ r k)) = Set.univ := by
      rw [← preimage_iUnion, hℱ_cov r, preimage_univ]
    exact Set.disjoint_left.mp hdisjStar hX (hEq_univ ▸ mem_univ X)
  obtain ⟨k, O, hO_mem, u, D, ⟨M, hM⟩, huD, huP₀, huO⟩ := hex_fin
  have huD_subB₁ : ∀ m, (u m : Set ℕ) ⊆ B₁ m ∧ (D m : Set ℕ) ⊆ B₁ m := fun m ↦ by
    let Z : CubeIdx d → InfSubNat := fun j ↦ InfSubNat.appendFinset (u j) (D j)
    have hZ : Z ∈ Set.univ.pi fun j ↦ ellentuckSet (u j) (D j) :=
      fun j _ ↦ appendFinset_mem_ellentuckSet (huD j)
    have hm := hP₀_B₁ (huP₀ hZ) m (mem_univ m)
    dsimp only at hm
    rw [ellentuckSet_empty, mem_infSubCube_iff] at hm
    have hZ_eq : (Z m : Set ℕ) = (u m : Set ℕ) ∪ D m := InfSubNat.coe_appendFinset (u m) (D m)
    rw [hZ_eq] at hm
    exact ⟨subset_union_left.trans hm, subset_union_right.trans hm⟩
  let stageOf (m : CubeIdx d) (x : ℕ) : ℕ :=
    if h : x ∈ B₁ m then (hB₁_mem m x h).choose else 0
  let _ : Fintype {m : CubeIdx d // m.1 < M} := fintypeActiveLt d M
  let n : ℕ := max (max r M)
    ((Finset.univ : Finset {m : CubeIdx d // m.1 < M}).sup fun m ↦ (u m.1).sup (stageOf m.1))
  have hr_le_n : r ≤ n := le_trans (le_max_left r M) (le_max_left _ _)
  have hM_le_n : M ≤ n := le_trans (le_max_right r M) (le_max_left _ _)
  have hu_sub_I : ∀ m : {m : CubeIdx d // m.1 < n}, u m.1 ⊆ I n m.1 := by
    rintro ⟨m, hmn⟩ x hx
    by_cases hmM : m.1 < M
    · have hst_le : stageOf m x ≤ n := by
        refine le_trans (Finset.le_sup (f := stageOf m) hx) ?_
        refine le_trans (Finset.le_sup (f := fun m' : {m' : CubeIdx d // m'.1 < M} ↦
          (u m'.1).sup (stageOf m'.1)) (Finset.mem_univ ⟨m, hmM⟩)) (le_max_right _ _)
      have hxB₁ : x ∈ B₁ m := (huD_subB₁ m).1 hx
      have hspec : x ∈ I (stageOf m x) m := by
        dsimp only [stageOf]; simp only [hxB₁, ↓reduceDIte]; exact (hB₁_mem m x hxB₁).choose_spec
      exact hI_mono (stageOf m x) n hst_le m hspec
    · exact absurd (hM m (le_of_not_gt hmM) ▸ hx) (Finset.notMem_empty x)
  let α : ∀ m : {m : CubeIdx d // m.1 < n}, {t : Finset ℕ // t ⊆ I n m.1} :=
    fun m ↦ ⟨u m.1, hu_sub_I m⟩
  have hu_eq : (fun m : CubeIdx d ↦ if hm : m.1 < n then (α ⟨m, hm⟩).1 else ∅) = u := by
    funext m
    by_cases hm : m.1 < n
    · simp [hm, α]
    · simp [hm, hM m (le_trans hM_le_n (le_of_not_gt hm))]
  have hProp_n := hΦ_stage n α r hr_le_n
  rw [hu_eq] at hProp_n
  let D' : CubeIdx d → InfSubNat := fun m ↦ (D m).dropFinset (I n m)
  have hD'_subD : ∀ m, (D' m : Set ℕ) ⊆ D m := fun m ↦ (D m).dropFinset_subset (I n m)
  have hD'_subC : ∀ m, (D' m : Set ℕ) ⊆ Cstar n m := fun m x hx ↦ by
    have hx_drop := InfSubNat.mem_dropFinset_iff.mp hx
    have hxB₁ : x ∈ B₁ m := (huD_subB₁ m).2 hx_drop.1
    rcases hB₁_sub_stage n m hxB₁ with hxI | hxC
    · exact False.elim ((lt_irrefl x) (hx_drop.2 x hxI))
    · exact hxC
  have huD'_sub : (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)) ⊆
      Set.univ.pi fun m ↦ ellentuckSet (u m) (D m) :=
    Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (u m) (hD'_subD m)
  have hk_Ostar : ∃ kStar : ℕ, ∃ OStar ∈ ℱ r kStar,
      (Set.univ.pi fun m ↦ ellentuckSet (u m) (Cstar n m)) ⊆ g ⁻¹' OStar := by
    rcases hProp_n with h | hno
    · exact h
    · exact False.elim (hno D' hD'_subC k O hO_mem (huD'_sub.trans huO))
  obtain ⟨kStar, OStar, hOStar_mem, hCstar_OStar⟩ := hk_Ostar
  let XStar : CubeIdx d → InfSubNat := X_of ⟨n, α⟩
  have hXStar_mem : XStar ∈ Set.univ.pi fun m ↦ ellentuckSet (u m) (Cstar n m) := by
    intro m hm
    dsimp only
    have hm_eq : (if hm' : m.1 < n then (α ⟨m, hm'⟩).1 else ∅) = u m := congrFun hu_eq m
    rw [← hm_eq]
    exact (hPair_ne ⟨n, α⟩).some_mem m hm
  have hgXStar_Y₀ : g XStar ∈ Y₀ := subset_closure ⟨⟨n, α⟩, rfl⟩
  have hgXStar_OStar : g XStar ∈ OStar := hCstar_OStar hXStar_mem
  obtain ⟨X, hX⟩ : (Set.univ.pi fun m ↦ ellentuckSet (u m) (D' m)).Nonempty :=
    Set.univ_pi_nonempty_iff.mpr fun m ↦
      ellentuckSet_nonempty_of_finsetLtInfSub ((huD m).mono_right (hD'_subD m))
  have hX_Cstar : X ∈ Set.univ.pi fun m ↦ ellentuckSet (u m) (Cstar n m) :=
    Set.pi_mono (fun m _ ↦ ellentuckSet_mono_right (u m) (hD'_subC m)) hX
  have hgX_OStar : g X ∈ OStar := hCstar_OStar hX_Cstar
  have hgX_Vr : g X ∈ V r := hu₁V (huP₀ (huD'_sub hX))
  have hdist_gt : (1 : ℝ) / ((r : ℝ) + 1) < dist (g X) (g XStar) :=
    lt_of_lt_of_le hgX_Vr (Metric.infDist_le_dist_of_mem hgXStar_Y₀)
  have hed_lt : (1 : ℝ≥0∞) / ((r : ℝ≥0∞) + 1) < edist (g X) (g XStar) := by
    have hof : (1 : ℝ≥0∞) / ((r : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((r : ℝ) + 1)) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hdist_pos : 0 < dist (g X) (g XStar) := lt_trans (by positivity) hdist_gt
    rw [hof, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hdist_pos).mpr hdist_gt
  have hed_le : edist (g X) (g XStar) ≤ 1 / ((r : ℝ≥0∞) + 1) :=
    (Metric.edist_le_ediam_of_mem hgX_OStar hgXStar_OStar).trans
      (hℱ_prop r kStar OStar hOStar_mem).2
  exact hed_lt.not_ge hed_le

/-- **Stem-preserving Ellentuck $d$-cube continuity reduction**: if
$f : ([\omega]^\omega)^d \to Y$ is stem-preserving $(r^d)$-measurable into a pseudometric space
$Y$, then every Ellentuck $d$-cube $\prod_{m < d} (s_m, A_m)^\omega$ ($s_m < A_m$) contains an
Ellentuck subcube $\prod_{m < d} (s_m, B_m)^\omega$ ($B_m \subseteq A_m$) on which $f$ is
continuous in the Euclidean product topology. -/
theorem exists_ellentuckCube_subset_continuousOn {d : ℕ∞}
    {Y : Type*} [PseudoMetricSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} (hf : IsStemMarczewskiRMeasurable f)
    (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat)
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
      ContinuousOn f (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) := by
  classical
  let g : (CubeIdx d → InfSubNat) → Y := f ∘ ellentuckStemTranslate s
  have hg : IsStemMarczewskiRMeasurableOnEmptyCube A g :=
    isStemMarczewskiRMeasurableOnEmptyCube_comp_stemTranslate hf hsA
  obtain ⟨B₁, Y₀, hB₁A, hY₀_closed, hY₀_ne, hY₀_sep, hB₁_Y₀⟩ :=
    exists_ellentuckCube_empty_subset_separable_closed A hg
  obtain ⟨y₀, hy₀⟩ := hY₀_ne
  let _ : Nonempty Y₀ := ⟨⟨y₀, hy₀⟩⟩
  let _ : TopologicalSpace.SeparableSpace Y₀ := hY₀_sep
  obtain ⟨D, hD⟩ := exists_dense_seq Y₀
  let j : Y₀ → (ℕ → unitInterval) := hilbertEmbed D
  have hj_ind : IsInducing j := isInducing_hilbertEmbed hD
  let g₀ : (CubeIdx d → InfSubNat) → Y₀ := fun X ↦
    if h : g X ∈ Y₀ then ⟨g X, h⟩ else ⟨y₀, hy₀⟩
  have hgB₁ : IsStemMarczewskiRMeasurableOnEmptyCube B₁ g :=
    isStemMarczewskiRMeasurableOnEmptyCube_mono hB₁A hg
  have hjg₀_open : ∀ U : Set (ℕ → unitInterval), IsOpen U →
      ∀ (t : CubeIdx d → Finset ℕ) (C : CubeIdx d → InfSubNat),
      (∀ m, FinsetLtInfSub (t m) (C m)) →
      (Set.univ.pi fun m ↦ ellentuckSet (t m) (C m)) ⊆
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₁ m)) →
      ∃ C' : CubeIdx d → InfSubNat, (∀ m, (C' m : Set ℕ) ⊆ C m) ∧
        ((Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ⊆ (j ∘ g₀) ⁻¹' U ∨
          Disjoint (Set.univ.pi fun m ↦ ellentuckSet (t m) (C' m)) ((j ∘ g₀) ⁻¹' U)) := by
    intro U hU t C htC hsub
    have hU_Y₀ : IsOpen (j ⁻¹' U) := hU.preimage hj_ind.continuous
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU_Y₀
    obtain ⟨C', hC', hsubV | hdisjV⟩ := hgB₁ V hV_open t C htC hsub
    · refine ⟨C', hC', Or.inl fun X hX ↦ ?_⟩
      have hXB₁ : X ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B₁ m) :=
        hsub (Set.pi_mono (fun m _ ↦ ellentuckSet_mono_right (t m) (hC' m)) hX)
      have hgX_Y₀ : g X ∈ Y₀ := hB₁_Y₀ hXB₁
      have hg₀_eq : (g₀ X : Y) = g X := by dsimp only [g₀]; simp only [hgX_Y₀, ↓reduceDIte]
      rw [Set.mem_preimage, Function.comp_apply, ← Set.mem_preimage, ← hV_eq,
        Set.mem_preimage, hg₀_eq]
      exact hsubV hX
    · refine ⟨C', hC', Or.inr (Set.disjoint_left.mpr fun X hX hXj ↦ ?_)⟩
      have hXB₁ : X ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B₁ m) :=
        hsub (Set.pi_mono (fun m _ ↦ ellentuckSet_mono_right (t m) (hC' m)) hX)
      have hgX_Y₀ : g X ∈ Y₀ := hB₁_Y₀ hXB₁
      have hg₀_eq : (g₀ X : Y) = g X := by dsimp only [g₀]; simp only [hgX_Y₀, ↓reduceDIte]
      have hmem : g₀ X ∈ j ⁻¹' U := hXj
      rw [← hV_eq, Set.mem_preimage, hg₀_eq] at hmem
      exact Set.disjoint_left.mp hdisjV hX hmem
  let _ : PseudoMetricSpace (ℕ → unitInterval) :=
    UniformSpace.pseudoMetricSpace (ℕ → unitInterval)
  obtain ⟨B₂, hB₂B₁, hcont_jg₀⟩ := exists_ellentuckCube_on_subset_continuousOn_of_compactSpace
    (fun _ ↦ ∅) B₁ (fun _ ↦ finsetLtInfSub_empty _) hjg₀_open
  have hcont_g₀ : ContinuousOn g₀ (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) := by
    rw [continuousOn_iff_continuous_domRestrict, hj_ind.continuous_iff]
    exact continuousOn_iff_continuous_domRestrict.mp hcont_jg₀
  have hcont_g : ContinuousOn g (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) := by
    have hcont_val : ContinuousOn (fun X ↦ (g₀ X : Y))
        (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) :=
      continuous_subtype_val.comp_continuousOn hcont_g₀
    refine hcont_val.congr fun X hX ↦ ?_
    have hXB₁ : X ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B₁ m) :=
      Set.pi_mono (fun m _ ↦ ellentuckSet_mono_right ∅ (hB₂B₁ m)) hX
    have hgX_Y₀ : g X ∈ Y₀ := hB₁_Y₀ hXB₁
    simp only [g₀, hgX_Y₀, ↓reduceDIte]
  have hB₂A : ∀ m, (B₂ m : Set ℕ) ⊆ A m := fun m ↦ (hB₂B₁ m).trans (hB₁A m)
  refine ⟨B₂, hB₂A, ?_⟩
  have hsB₂ : ∀ m, FinsetLtInfSub (s m) (B₂ m) := fun m ↦ (hsA m).mono_right (hB₂A m)
  have hmaps : MapsTo (ellentuckStemStrip s)
      (Set.univ.pi fun m ↦ ellentuckSet (s m) (B₂ m))
      (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) := by
    intro Y hY
    have himg : Y ∈ ellentuckStemTranslate s '' (Set.univ.pi fun m ↦ ellentuckSet ∅ (B₂ m)) := by
      simpa only [image_ellentuckStemTranslate_pi_empty hsA hB₂A] using hY
    rcases himg with ⟨X, hX, rfl⟩
    simpa only [ellentuckStemStrip_ellentuckStemTranslate_of_mem hsB₂ hX] using hX
  have hcomp : ContinuousOn (g ∘ ellentuckStemStrip s)
      (Set.univ.pi fun m ↦ ellentuckSet (s m) (B₂ m)) :=
    hcont_g.comp (continuous_ellentuckStemStrip s).continuousOn hmaps
  refine hcomp.congr fun Y hY ↦ ?_
  exact congrArg f (ellentuckStemTranslate_ellentuckStemStrip_of_mem hsB₂ hY).symm

/-- **Stem-preserving Ellentuck $d$-cube continuity reduction (cube-family form)**: every
Ellentuck $d$-cube $P$ contains an Ellentuck $d$-cube $Q \subseteq P$ on which a stem-preserving
$(r^d)$-measurable map into a pseudometric space is Euclidean-continuous. -/
theorem exists_ellentuckCube_subset_continuousOn' {d : ℕ∞}
    {Y : Type*} [PseudoMetricSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} (hf : IsStemMarczewskiRMeasurable f)
    {P : Set (CubeIdx d → InfSubNat)} (hP : P ∈ ellentuckCubes d) :
    ∃ Q ∈ ellentuckCubes d, Q ⊆ P ∧ ContinuousOn f Q := by
  rw [mem_ellentuckCubes_iff, isEllentuckCube_iff] at hP
  rcases hP with ⟨s, A, hsA, rfl⟩
  obtain ⟨B, hBA, hcont⟩ := exists_ellentuckCube_subset_continuousOn hf s A hsA
  exact ⟨Set.univ.pi fun m ↦ ellentuckSet (s m) (B m),
    mem_ellentuckCubes_iff.mpr (isEllentuckCube_iff.mpr
      ⟨s, B, fun m ↦ (hsA m).mono_right (hBA m), rfl⟩),
    Set.pi_mono fun m _ ↦ ellentuckSet_mono_right (s m) (hBA m), hcont⟩

/-- For $d \le 1$, any $(r^d)$-measurable map $f : ([\omega]^\omega)^d \to Y$ into a pseudometric
space reduces to a Euclidean-continuous map on a stem-preserving Ellentuck subcube. -/
theorem exists_ellentuckCube_subset_continuousOn_of_le_one {d : ℕ∞} (hd : d ≤ 1)
    {Y : Type*} [PseudoMetricSpace Y]
    {f : (CubeIdx d → InfSubNat) → Y} (hf : IsMarczewskiRMeasurable f)
    (s : CubeIdx d → Finset ℕ) (A : CubeIdx d → InfSubNat)
    (hsA : ∀ m, FinsetLtInfSub (s m) (A m)) :
    ∃ B : CubeIdx d → InfSubNat, (∀ m, (B m : Set ℕ) ⊆ A m) ∧
      ContinuousOn f (Set.univ.pi fun m ↦ ellentuckSet (s m) (B m)) :=
  exists_ellentuckCube_subset_continuousOn
    ((isStemMarczewskiRMeasurable_iff_of_le_one hd).mpr hf) s A hsA

/-- A function $f : [\omega]^\omega \to Y$ into a pseudometric space $Y$ is completely Ramsey
measurable iff every Ellentuck basic set $(s, A)^\omega$ ($s < A$) contains a sub-basic set
$(s, B)^\omega$ ($B \subseteq A$) on which $f$ is continuous in the Euclidean topology on
$[\omega]^\omega$. -/
theorem isCompletelyRamseyMeasurable_iff_forall_ellentuckSet_continuousOn
    {Y : Type*} [PseudoMetricSpace Y] {f : InfSubNat → Y} :
    (∀ U : Set Y, IsOpen U → IsCompletelyRamsey (f ⁻¹' U)) ↔
      ∀ (s : Finset ℕ) (A : InfSubNat), FinsetLtInfSub s A →
        ∃ B : InfSubNat, (B : Set ℕ) ⊆ A ∧ ContinuousOn f (ellentuckSet s B) := by
  let e : (CubeIdx 1 → InfSubNat) ≃ₜ InfSubNat := Homeomorph.funUnique (CubeIdx 1) InfSubNat
  refine ⟨fun hf s A hsA ↦ ?_, fun hcont U hU ↦ ?_⟩
  · have hmeas : IsMarczewskiRMeasurable (d := 1) (f ∘ e) :=
      isMarczewskiRMeasurable_iff.mpr fun U hU ↦ isMarczewskiR_one_iff.mpr (hf U hU)
    obtain ⟨B', hB'A, hcont'⟩ := exists_ellentuckCube_subset_continuousOn_of_le_one (d := 1) le_rfl
      hmeas (fun _ ↦ s) (fun _ ↦ A) (fun _ ↦ hsA)
    let i0 : CubeIdx 1 := default
    exact ⟨B' i0, hB'A i0, by
      simpa [Function.comp_def] using
        (hcont'.comp e.symm.continuous.continuousOn fun X hX m _ ↦ by
          simpa [e, Subsingleton.elim m i0] using hX)⟩
  · rw [isCompletelyRamsey_iff]
    intro s A hsA
    obtain ⟨B, hBA, hcontB⟩ := hcont s A hsA
    obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hcontB U hU
    obtain ⟨C, hCB, hCV | hCdisj⟩ :=
      (isCompletelyRamsey_iff.mp hV_open.isCompletelyRamsey) s B (hsA.mono_right hBA)
    · refine ⟨C, hCB.trans hBA, Or.inl fun X hX ↦ ?_⟩
      have hXV : X ∈ V ∩ ellentuckSet s B := ⟨hCV hX, ellentuckSet_mono_right s hCB hX⟩
      exact (hV_eq.symm ▸ hXV).1
    · refine ⟨C, hCB.trans hBA, Or.inr (Set.disjoint_left.mpr fun X hX hfX ↦ ?_)⟩
      have hX_pre : X ∈ f ⁻¹' U ∩ ellentuckSet s B := ⟨hfX, ellentuckSet_mono_right s hCB hX⟩
      rw [hV_eq] at hX_pre; exact Set.disjoint_left.mp hCdisj hX hX_pre.1

/-- **Counterexample to the uncompactified empty-stem bounded-diameter step**: for every nonzero
dimension $0 < d$, the map $f(X) = \min(X_0)$ into $\mathbb{R}$ is Euclidean-continuous and
stem-preserving $(r^d)$-measurable, yet no empty-stem Ellentuck $d$-cube
$\prod_{m < d} (\emptyset, B_m)^\omega$ maps into any set $U \subseteq \mathbb{R}$ of extended
diameter $< 1$. -/
theorem not_exists_empty_stem_ediam_lt_one_min_real {d : ℕ∞} (hd : 0 < d) :
    let f : (CubeIdx d → InfSubNat) → ℝ := fun X ↦ ((X ⟨0, hd⟩).min : ℝ)
    Continuous f ∧ IsStemMarczewskiRMeasurable f ∧
      ∀ (B : CubeIdx d → InfSubNat) (U : Set ℝ), Metric.ediam U < 1 →
        ¬ ((Set.univ.pi fun m ↦ ellentuckSet ∅ (B m)) ⊆ f ⁻¹' U) := by
  classical
  let i0 : CubeIdx d := ⟨0, hd⟩
  let f : (CubeIdx d → InfSubNat) → ℝ := fun X ↦ ((X i0).min : ℝ)
  have hf_cont : Continuous f :=
    continuous_of_discreteTopology.comp (InfSubNat.continuous_min.comp (continuous_apply i0))
  have hf_meas : IsStemMarczewskiRMeasurable f := by
    rw [isStemMarczewskiRMeasurable_iff]; intro U _; rw [isStemMarczewskiR_iff]; intro s A hsA
    by_cases hne : (s i0).Nonempty
    · let a₀ : ℕ := (s i0).min' hne
      have hconst : ∀ X ∈ Set.univ.pi fun m ↦ ellentuckSet (s m) (A m), f X = (a₀ : ℝ) := by
        intro X hX
        have hXm := (mem_ellentuckSet_iff_max_lt_min (hsA i0)).mp (hX i0 (mem_univ i0))
        have hmin_eq : (X i0).min = a₀ := le_antisymm
          ((X i0).min_le (hXm.1 (Finset.min'_mem (s i0) hne)))
          ((hXm.2.1 (X i0).min_mem).elim
            (fun hA ↦ (hsA i0 _ (Finset.min'_mem (s i0) hne) _ hA).le)
            (Finset.min'_le (s i0) _))
        simp [f, hmin_eq]
      by_cases ha₀ : (a₀ : ℝ) ∈ U
      · exact ⟨A, fun _ ↦ Subset.rfl, Or.inl fun X hX ↦ by simpa [hconst X hX] using ha₀⟩
      · exact ⟨A, fun _ ↦ Subset.rfl,
          Or.inr (Set.disjoint_left.mpr fun X hX hfX ↦ ha₀ (hconst X hX ▸ hfX))⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      let S₀ : Set ℕ := {n : ℕ | n ∈ A i0 ∧ (n : ℝ) ∈ U}
      have hupd_sub : ∀ B0 : InfSubNat, (B0 : Set ℕ) ⊆ A i0 →
          ∀ m, (Function.update A i0 B0 m : Set ℕ) ⊆ A m := fun B0 hB0 m ↦ by
        rcases eq_or_ne m i0 with rfl | hm <;> [simpa using hB0; simp [hm]]
      by_cases hinf : S₀.Infinite
      · refine ⟨Function.update A i0 ⟨S₀, hinf⟩, hupd_sub _ fun _ h ↦ h.1, Or.inl fun X hX ↦ ?_⟩
        have hX0 := hX i0 (mem_univ i0)
        simp only [Function.update_self, hne, ellentuckSet_empty, mem_infSubCube_iff] at hX0
        exact (hX0 (X i0).min_mem).2
      · have hfin : S₀.Finite := Set.not_infinite.mp hinf
        let B0 : InfSubNat := (A i0).dropFinset hfin.toFinset
        refine ⟨Function.update A i0 B0, hupd_sub B0 ((A i0).dropFinset_subset _),
          Or.inr (Set.disjoint_left.mpr fun X hX hfX ↦ ?_)⟩
        have hX0 := hX i0 (mem_univ i0)
        simp only [Function.update_self, hne, ellentuckSet_empty, mem_infSubCube_iff] at hX0
        have hmemB0 : (X i0).min ∈ B0 := hX0 (X i0).min_mem
        exact (lt_irrefl _) ((InfSubNat.mem_dropFinset_iff.mp hmemB0).2 _
          (hfin.mem_toFinset.mpr ⟨(A i0).dropFinset_subset _ hmemB0, hfX⟩))
  refine ⟨hf_cont, hf_meas, fun B U hU_diam hsub ↦ ?_⟩
  let X₀ : CubeIdx d → InfSubNat := B
  let X₁ : CubeIdx d → InfSubNat := Function.update B i0 ((B i0).dropUpTo (B i0).min)
  have hX₀ : X₀ ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B m) := fun m _ ↦ by
    dsimp only; rw [ellentuckSet_empty, mem_infSubCube_iff]
  have hX₁ : X₁ ∈ Set.univ.pi fun m ↦ ellentuckSet ∅ (B m) := fun m _ ↦ by
    dsimp only; rw [ellentuckSet_empty, mem_infSubCube_iff]
    rcases eq_or_ne m i0 with rfl | hm <;>
      [simpa [X₁] using (B i0).dropUpTo_subset _; simp [X₁, hm]]
  have hmin_lt : (X₀ i0).min < (X₁ i0).min :=
    (InfSubNat.mem_dropUpTo_iff.mp
      (by simp [X₁] : (X₁ i0).min ∈ (B i0).dropUpTo (B i0).min)).2
  have hdist_ge : (1 : ℝ) ≤ dist (f X₀) (f X₁) := by
    have hle_real : ((X₀ i0).min : ℝ) + 1 ≤ ((X₁ i0).min : ℝ) := by exact_mod_cast hmin_lt
    have hdiff : (1 : ℝ) ≤ f X₁ - f X₀ := by dsimp [f]; linarith
    exact hdiff.trans (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _)
  have hed_ge : (1 : ℝ≥0∞) ≤ edist (f X₀) (f X₁) := by
    rw [edist_dist]; simpa using ENNReal.ofReal_le_ofReal hdist_ge
  exact (hed_ge.trans (Metric.edist_le_ediam_of_mem (hsub hX₀) (hsub hX₁))).not_gt hU_diam

end EllentuckContinuityReduction

end Papers.arxiv_2506_06458

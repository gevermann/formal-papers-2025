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

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Papers.arxiv_2506_06458.SilverFusion

import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Topology.Bases
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Disjoint Additive Families and Bernstein Union Theorems

This module develops the general Marczewski–Burstin disjoint additive splitting and Bernstein
transfinite union machinery, and applies it to $s^d$, $s^d_0$, $v^d$, and $v^d_0$:

1. **Additive families**: `IsBurstinAdditive`, `IsMarczewskiSAdditive`, `IsMarczewskiVAdditive`.
2. **Bit-splitting & compact-tree continuum engine**:
   `exists_disjoint_not_null_of_injective_nat_bool`,
   `exists_subcube_disjoint_pair_of_burstinAdditive`,
   `card_inter_eq_continuum_of_compact_burstinAdditive`.
3. **General Bernstein transfinite union engine**:
   `isMarczewskiBurstinNull_iUnion_of_card_le_continuum`,
   `isMarczewskiBurstinNull_iUnion_of_secondCountable_isClosed`,
   `isMarczewskiBurstinNull_subcubes_iUnion_of_card_le_continuum`.
4. **Applications & errata counterexamples**:
   `card_inter_perfectCube_eq_continuum_of_disjoint_s_additive`,
   `exists_disjoint_isMarczewskiSAdditive_card_ne_continuum`,
   `card_inter_silverCube_eq_continuum_of_disjoint_v_additive`,
   `exists_disjoint_isMarczewskiVAdditive_card_ne_continuum`,
   `isMarczewskiSNull_iUnion_of_disjoint_s_additive`,
   `isMarczewskiSNull_subcubes_iUnion_of_disjoint_s_additive`,
   `isMarczewskiVNull_iUnion_of_disjoint_v_additive`,
   `isMarczewskiVNull_subcubes_iUnion_of_disjoint_v_additive`.

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 3 (Lemma 1 at L424–428, repaired with $\mathcal{A} \subseteq s^d_0$):
  `card_inter_perfectCube_eq_continuum_of_disjoint_s_additive`.
- Section 3 (Corollary 1 at L446–450, repaired with $\mathcal{A} \subseteq v^d_0$):
  `card_inter_silverCube_eq_continuum_of_disjoint_v_additive`.
- Section 3 (Corollary 2 at L454–467):
  `isMarczewskiSNull_iUnion_of_disjoint_s_additive`,
  `isMarczewskiSNull_subcubes_iUnion_of_disjoint_s_additive`.
- Section 3 (Corollary 3 at L471–474):
  `isMarczewskiVNull_iUnion_of_disjoint_v_additive`,
  `isMarczewskiVNull_subcubes_iUnion_of_disjoint_v_additive`.

## Formalization Notes

- Section 3 (Lemma 1 at L424–428 and Corollary 1 at L446–450): omit the hypothesis
  $\mathcal{A} \subseteq s^d_0$ (resp. $\mathcal{A} \subseteq v^d_0$), under which $A_{()} = \Omega$
  on $I = \mathrm{Unit}$ is disjoint and additive yet meets any cube in $1 \neq \mathfrak{c}$ index;
  witnessed by `exists_disjoint_isMarczewskiSAdditive_card_ne_continuum` and
  `exists_disjoint_isMarczewskiVAdditive_card_ne_continuum`.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology Descriptive Cardinal
open scoped Cardinal ENNReal

section AdditiveDefinitions

universe u v

/-- A family of sets $A : I \to \mathcal{P}(\Omega)$ is $\mathcal{F}$-**Burstin-additive** if
for every $J \subseteq I$, the union $\bigcup_{i \in J} A_i$ belongs to $\mathcal{S}(\mathcal{F})$.
-/
def IsBurstinAdditive {Ω : Type u} {I : Type v} (ℱ : Set (Set Ω)) (A : I → Set Ω) : Prop :=
  ∀ J : Set I, IsMarczewskiBurstin ℱ (⋃ i ∈ J, A i)

/-- Definitional unfolding of `IsBurstinAdditive`. -/
lemma isBurstinAdditive_def {Ω : Type u} {I : Type v} (ℱ : Set (Set Ω)) (A : I → Set Ω) :
    IsBurstinAdditive ℱ A = ∀ J : Set I, IsMarczewskiBurstin ℱ (⋃ i ∈ J, A i) := by
  rfl

/-- Unfolding characterization of `IsBurstinAdditive`. -/
@[simp, grind =]
lemma isBurstinAdditive_iff {Ω : Type u} {I : Type v} {ℱ : Set (Set Ω)} {A : I → Set Ω} :
    IsBurstinAdditive ℱ A ↔ ∀ J : Set I, IsMarczewskiBurstin ℱ (⋃ i ∈ J, A i) := by
  exact Iff.rfl

/-- A family $A : I \to \mathcal{P}(\prod_{m < d} X_m)$ is $(s^d)$-additive if every subunion is
in $(s^d)$. -/
abbrev IsMarczewskiSAdditive {d : ℕ∞} {X : CubeIdx d → Type u} [∀ m, TopologicalSpace (X m)]
    {I : Type v} (A : I → Set (∀ m, X m)) : Prop :=
  IsBurstinAdditive (perfectCubes d X) A

/-- Definitional unfolding of `IsMarczewskiSAdditive`. -/
lemma isMarczewskiSAdditive_def {d : ℕ∞} {X : CubeIdx d → Type u} [∀ m, TopologicalSpace (X m)]
    {I : Type v} (A : I → Set (∀ m, X m)) :
    IsMarczewskiSAdditive A = IsBurstinAdditive (perfectCubes d X) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiSAdditive`. -/
lemma isMarczewskiSAdditive_iff {d : ℕ∞} {X : CubeIdx d → Type u} [∀ m, TopologicalSpace (X m)]
    {I : Type v} {A : I → Set (∀ m, X m)} :
    IsMarczewskiSAdditive A ↔ ∀ J : Set I, IsMarczewskiS (⋃ i ∈ J, A i) :=
  isBurstinAdditive_iff

/-- A family $A : I \to \mathcal{P}((2^\omega)^d)$ is $(v^d)$-additive if every subunion is in
$(v^d)$. -/
abbrev IsMarczewskiVAdditive {d : ℕ∞} {I : Type v} (A : I → Set (CubeIdx d → (ℕ → Bool))) :
    Prop :=
  IsBurstinAdditive (silverCubes d) A

/-- Definitional unfolding of `IsMarczewskiVAdditive`. -/
lemma isMarczewskiVAdditive_def {d : ℕ∞} {I : Type v} (A : I → Set (CubeIdx d → (ℕ → Bool))) :
    IsMarczewskiVAdditive A = IsBurstinAdditive (silverCubes d) A := by
  rfl

/-- Unfolding characterization of `IsMarczewskiVAdditive`. -/
lemma isMarczewskiVAdditive_iff {d : ℕ∞} {I : Type v} {A : I → Set (CubeIdx d → (ℕ → Bool))} :
    IsMarczewskiVAdditive A ↔ ∀ J : Set I, IsMarczewskiV (⋃ i ∈ J, A i) :=
  isBurstinAdditive_iff

/-- Restriction of Marczewski–Burstin measurability to subcubes `{Q ∈ ℱ | Q ⊆ P}`. -/
lemma IsMarczewskiBurstin.subcubes {Ω : Type u} {ℱ : Set (Set Ω)} {S : Set Ω}
    (hS : IsMarczewskiBurstin ℱ S) (P : Set Ω) :
    IsMarczewskiBurstin {Q ∈ ℱ | Q ⊆ P} S := by
  rw [isMarczewskiBurstin_iff_subset_or_disjoint]
  rintro Q ⟨hQ, hQP⟩
  obtain ⟨R, hR, hRQ, hsub⟩ := (isMarczewskiBurstin_iff_subset_or_disjoint.mp hS) Q hQ
  exact ⟨R, ⟨hR, hRQ.trans hQP⟩, hRQ, hsub⟩

/-- Restriction of `IsBurstinAdditive` to subcubes `{Q ∈ ℱ | Q ⊆ P}`. -/
lemma IsBurstinAdditive.subcubes {Ω : Type u} {I : Type v} {ℱ : Set (Set Ω)} {A : I → Set Ω}
    (hA : IsBurstinAdditive ℱ A) (P : Set Ω) : IsBurstinAdditive {Q ∈ ℱ | Q ⊆ P} A :=
  fun J ↦ (hA J).subcubes P

end AdditiveDefinitions

section BitSplittingAndTree

universe u v

private lemma mk_nat_bool : #(ℕ → Bool) = 𝔠 := by
  rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]; simp [Cardinal.two_power_aleph0]

/-- **Bit-coordinate splitting lemma**: if a pairwise disjoint family
$A : I \to \mathcal{P}(\Omega)$ covers a set $Q$ admitting an injection into $2^\omega$, and
$\mathrm{NullOnQ}$ is a downward- and $\sigma$-closed predicate containing every $A_i$ ($i \in J$)
yet not $Q$, then $J$ splits into disjoint subsets $J_0, J_1 \subseteq J$ whose unions are both
not in $\mathrm{NullOnQ}$. -/
theorem exists_disjoint_not_null_of_injective_nat_bool {Ω : Type u} {I : Type v}
    {A : I → Set Ω} (hdisj : Pairwise (Disjoint on A))
    {Q : Set Ω} {J : Set I} (hQ_cov : Q ⊆ ⋃ i ∈ J, A i)
    {emb : Q → (ℕ → Bool)} (hemb : Injective emb)
    {NullOnQ : Set Ω → Prop} (hQ_not_null : ¬ NullOnQ Q)
    (hNull_empty : NullOnQ ∅)
    (hNull_mono : ∀ ⦃E₁ E₂ : Set Ω⦄, E₁ ⊆ E₂ → NullOnQ E₂ → NullOnQ E₁)
    (hNull_iUnion : ∀ E : ℕ → Set Ω, (∀ n, NullOnQ (E n)) → NullOnQ (⋃ n, E n))
    (hFree : ∀ i ∈ J, NullOnQ (A i)) :
    ∃ J₀ J₁ : Set I, Disjoint J₀ J₁ ∧ J₀ ⊆ J ∧ J₁ ⊆ J ∧
      ¬ NullOnQ (⋃ i ∈ J₀, A i) ∧ ¬ NullOnQ (⋃ i ∈ J₁, A i) := by
  classical
  let J' : Set I := {i ∈ J | (A i ∩ Q).Nonempty}
  have hQ_cov' : Q ⊆ ⋃ i ∈ J', A i := fun x hxQ ↦ by
    obtain ⟨i, hiJ, hxA⟩ := mem_iUnion₂.mp (hQ_cov hxQ)
    exact mem_iUnion₂.mpr ⟨i, ⟨hiJ, ⟨x, hxA, hxQ⟩⟩, hxA⟩
  choose x_rep hx_rep using fun i : J' ↦ i.2.2
  let g : J' → (ℕ → Bool) := fun i ↦ emb ⟨x_rep i, (hx_rep i).2⟩
  have hg_inj : Injective g := by
    intro i₁ i₂ hEq
    have hx_eq : x_rep i₁ = x_rep i₂ := congrArg Subtype.val (hemb hEq)
    by_contra hne
    have hi_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hdisj hi_ne) (hx_rep i₁).1 (hx_eq ▸ (hx_rep i₂).1)
  by_contra hno
  push Not at hno
  have hcoord : ∀ n : ℕ, ∃ b : Bool,
      NullOnQ (⋃ i ∈ {i : I | ∃ hi : i ∈ J', g ⟨i, hi⟩ n ≠ b}, A i) := fun n ↦ by
    let K : Bool → Set I := fun c ↦ {i : I | ∃ hi : i ∈ J', g ⟨i, hi⟩ n = c}
    have hK_disj : Disjoint (K false) (K true) := disjoint_left.mpr fun i ⟨_, h0⟩ ⟨_, h1⟩ ↦ by
      have h' := h0.symm.trans h1; cases h'
    have hEq_ne : ∀ b : Bool,
        (⋃ i ∈ {i : I | ∃ hi : i ∈ J', g ⟨i, hi⟩ n ≠ b}, A i) = ⋃ i ∈ K (!b), A i := fun b ↦
      iUnion_congr fun i ↦ iUnion_congr_Prop (by cases b <;> simp [K]) fun _ ↦ rfl
    by_cases h0_null : NullOnQ (⋃ i ∈ K false, A i)
    · exact ⟨true, by rwa [hEq_ne true]⟩
    · exact ⟨false, by
        rw [hEq_ne false]
        exact hno (K false) (K true) hK_disj (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.1) h0_null⟩
  choose b hb using hcoord
  let E : ℕ → Set Ω := fun n ↦ ⋃ i ∈ {i : I | ∃ hi : i ∈ J', g ⟨i, hi⟩ n ≠ b n}, A i
  let K_match : Set I := {i : I | ∃ hi : i ∈ J', ∀ n : ℕ, g ⟨i, hi⟩ n = b n}
  have hK_sub : K_match.Subsingleton := fun _ ⟨_, h₁⟩ _ ⟨_, h₂⟩ ↦
    congrArg Subtype.val (hg_inj (funext fun n ↦ (h₁ n).trans (h₂ n).symm))
  have hK_null : NullOnQ (⋃ i ∈ K_match, A i) := by
    rcases K_match.eq_empty_or_nonempty with hEmp | ⟨i₀, hi₀⟩
    · simpa [hEmp] using hNull_empty
    · exact hNull_mono (iUnion₂_subset fun i hi ↦ by rw [hK_sub hi hi₀]) (hFree i₀ hi₀.1.1)
  let seq : ℕ → Set Ω := fun n ↦ match n with | 0 => ⋃ i ∈ K_match, A i | k + 1 => E k
  have hUnion_sub : Q ⊆ ⋃ n : ℕ, seq n := fun x hxQ ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hQ_cov' hxQ)
    by_cases hall : ∀ n : ℕ, g ⟨i, hi⟩ n = b n
    · exact mem_iUnion.mpr ⟨0, mem_iUnion₂.mpr ⟨i, ⟨hi, hall⟩, hxi⟩⟩
    · obtain ⟨n, hn⟩ := not_forall.mp hall
      exact mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨i, ⟨hi, hn⟩, hxi⟩⟩
  exact hQ_not_null (hNull_mono hUnion_sub
    (hNull_iUnion seq fun n ↦ match n with | 0 => hK_null | k + 1 => hb k))

/-- **Burstin-additive subcube splitting**: inside any $Q \in \mathcal{F}$ covered by
$\bigcup_{i \in J} A_i$, given a point injection $Q \to 2^\omega$, relative countable avoidance
below $Q$, freeness, and $\mathcal{F}$-Burstin additivity, $J$ splits into two disjoint subsets
$J_0, J_1 \subseteq J$ each supporting a cube $R_b \in \mathcal{F}$ with
$R_b \subseteq Q \cap \bigcup_{i \in J_b} A_i$. -/
theorem exists_subcube_disjoint_pair_of_burstinAdditive {Ω : Type u} {I : Type v}
    {ℱ : Set (Set Ω)} {A : I → Set Ω} (hdisj : Pairwise (Disjoint on A))
    (hadd : IsBurstinAdditive ℱ A) {Q : Set Ω} (hQ : Q ∈ ℱ)
    (hnonempty : ∀ R ∈ ℱ, R ⊆ Q → R.Nonempty)
    {J : Set I} (hQ_cov : Q ⊆ ⋃ i ∈ J, A i)
    {emb : Q → (ℕ → Bool)} (hemb : Injective emb)
    (hAvoid : ∀ R ∈ ℱ, R ⊆ Q → ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {W ∈ ℱ | W ⊆ R} (B n)) →
      ∃ W ∈ ℱ, W ⊆ R ∧ Disjoint W (⋃ n, B n))
    (hFree : ∀ i ∈ J, IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ Q} (A i)) :
    ∃ J₀ J₁ : Set I, ∃ R₀ R₁ : Set Ω,
      Disjoint J₀ J₁ ∧ J₀ ⊆ J ∧ J₁ ⊆ J ∧
      R₀ ∈ ℱ ∧ R₀ ⊆ Q ∧ R₀ ⊆ ⋃ i ∈ J₀, A i ∧
      R₁ ∈ ℱ ∧ R₁ ⊆ Q ∧ R₁ ⊆ ⋃ i ∈ J₁, A i := by
  let NullOnQ : Set Ω → Prop := IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ Q}
  have hQ_not_null : ¬ NullOnQ Q := fun hnull ↦ by
    obtain ⟨R, hR, hRQ, hDR⟩ := (isMarczewskiBurstinNull_subcubes_iff.mp hnull) Q hQ Subset.rfl
    obtain ⟨x, hxR⟩ := hnonempty R hR hRQ
    exact hDR.notMem_of_mem_left hxR (hRQ hxR)
  have hNull_iUnion : ∀ E : ℕ → Set Ω, (∀ n, NullOnQ (E n)) → NullOnQ (⋃ n, E n) := fun E hE ↦
    isMarczewskiBurstinNull_subcubes_iff.mpr fun R hR hRQ ↦
      hAvoid R hR hRQ E fun n ↦ isMarczewskiBurstinNull_subcubes_iff.mpr fun W hW hWR ↦
        (isMarczewskiBurstinNull_subcubes_iff.mp (hE n)) W hW (hWR.trans hRQ)
  obtain ⟨J₀, J₁, hJdisj, hJ₀, hJ₁, hnot0, hnot1⟩ :=
    exists_disjoint_not_null_of_injective_nat_bool hdisj hQ_cov hemb hQ_not_null
      (isMarczewskiBurstinNull_empty _) (fun _ _ h hE ↦ hE.mono h) hNull_iUnion hFree
  have hex_cube : ∀ Jb : Set I, ¬ NullOnQ (⋃ i ∈ Jb, A i) →
      ∃ R ∈ ℱ, R ⊆ Q ∧ R ⊆ ⋃ i ∈ Jb, A i := fun Jb hnot ↦ by
    change ¬ IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ Q} (⋃ i ∈ Jb, A i) at hnot
    rw [isMarczewskiBurstinNull_subcubes_iff] at hnot; push Not at hnot
    obtain ⟨W, hW, hWQ, hnotdisj⟩ := hnot
    obtain ⟨R, hR, hRW, hR_sub | hR_disj⟩ :=
      (isMarczewskiBurstin_iff_subset_or_disjoint.mp (hadd Jb)) W hW
    · exact ⟨R, hR, hRW.trans hWQ, hR_sub⟩
    · exact False.elim (hnotdisj R hR hRW hR_disj)
  obtain ⟨R₀, hR₀, hR₀Q, hR₀cov⟩ := hex_cube J₀ hnot0
  obtain ⟨R₁, hR₁, hR₁Q, hR₁cov⟩ := hex_cube J₁ hnot1
  exact ⟨J₀, J₁, R₀, R₁, hJdisj, hJ₀, hJ₁, hR₀, hR₀Q, hR₀cov, hR₁, hR₁Q, hR₁cov⟩

private structure CompactTreeNode {Ω : Type u} {I : Type v} [TopologicalSpace Ω]
    (ℱ : Set (Set Ω)) (A : I → Set Ω) (P : Set Ω) where
  J : Set I
  K : Set Ω
  hK_mem : K ∈ ℱ
  hKP : K ⊆ P
  hK_cov : K ⊆ ⋃ i ∈ J, A i
  hK_comp : IsCompact K
  hK_ne : K.Nonempty

private noncomputable def compactTreeSplit {Ω : Type u} {I : Type v} [TopologicalSpace Ω]
    {ℱ : Set (Set Ω)} {A : I → Set Ω} {P : Set Ω}
    (hdisj : Pairwise (Disjoint on A)) (hadd : IsBurstinAdditive ℱ A)
    (hCompact : ∀ R ∈ ℱ, R ⊆ P → ∃ K ∈ ℱ, K ⊆ R ∧ IsCompact K ∧ K.Nonempty)
    {emb : P → (ℕ → Bool)} (hemb : Injective emb)
    (hAvoid : ∀ R ∈ ℱ, R ⊆ P → ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {W ∈ ℱ | W ⊆ R} (B n)) →
      ∃ W ∈ ℱ, W ⊆ R ∧ Disjoint W (⋃ n, B n))
    (hNull : ∀ i : I, IsMarczewskiBurstinNull {W ∈ ℱ | W ⊆ P} (A i))
    (nd : CompactTreeNode ℱ A P) :
    {pr : CompactTreeNode ℱ A P × CompactTreeNode ℱ A P //
      Disjoint pr.1.J pr.2.J ∧ pr.1.K ⊆ nd.K ∧ pr.2.K ⊆ nd.K} := by
  classical
  have hne : ∀ R ∈ ℱ, R ⊆ nd.K → R.Nonempty := fun R hR hRK ↦
    let ⟨_, _, hKR, _, hKne⟩ := hCompact R hR (hRK.trans nd.hKP); hKne.mono hKR
  have hembK : Injective (fun x : nd.K ↦ emb ⟨x.1, nd.hKP x.2⟩) := fun _ _ hxy ↦
    Subtype.ext (congrArg (fun z : P ↦ z.1) (hemb hxy))
  have hFreeK : ∀ i ∈ nd.J, IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ nd.K} (A i) := fun i _ ↦
    isMarczewskiBurstinNull_subcubes_iff.mpr fun R hR hRK ↦
      (isMarczewskiBurstinNull_subcubes_iff.mp (hNull i)) R hR (hRK.trans nd.hKP)
  have hex := exists_subcube_disjoint_pair_of_burstinAdditive hdisj hadd nd.hK_mem hne nd.hK_cov
    hembK (fun R hR hRK ↦ hAvoid R hR (hRK.trans nd.hKP)) hFreeK
  let J₀ := hex.choose; let J₁ := hex.choose_spec.choose
  let R₀ := hex.choose_spec.choose_spec.choose
  let R₁ := hex.choose_spec.choose_spec.choose_spec.choose
  have hs := hex.choose_spec.choose_spec.choose_spec.choose_spec
  let hc₀ := hCompact R₀ hs.2.2.2.1 (hs.2.2.2.2.1.trans nd.hKP)
  let hc₁ := hCompact R₁ hs.2.2.2.2.2.2.1 (hs.2.2.2.2.2.2.2.1.trans nd.hKP)
  exact ⟨(⟨J₀, hc₀.choose, hc₀.choose_spec.1, (hc₀.choose_spec.2.1.trans hs.2.2.2.2.1).trans
      nd.hKP, hc₀.choose_spec.2.1.trans hs.2.2.2.2.2.1,
      hc₀.choose_spec.2.2.1, hc₀.choose_spec.2.2.2⟩,
    ⟨J₁, hc₁.choose, hc₁.choose_spec.1, (hc₁.choose_spec.2.1.trans hs.2.2.2.2.2.2.2.1).trans
      nd.hKP, hc₁.choose_spec.2.1.trans hs.2.2.2.2.2.2.2.2,
      hc₁.choose_spec.2.2.1, hc₁.choose_spec.2.2.2⟩),
    hs.1, hc₀.choose_spec.2.1.trans hs.2.2.2.2.1, hc₁.choose_spec.2.1.trans hs.2.2.2.2.2.2.2.1⟩

private noncomputable def compactTreeAt {Ω : Type u} {I : Type v} [TopologicalSpace Ω]
    {ℱ : Set (Set Ω)} {A : I → Set Ω} {P : Set Ω}
    (split : ∀ nd : CompactTreeNode ℱ A P,
      {pr : CompactTreeNode ℱ A P × CompactTreeNode ℱ A P //
        Disjoint pr.1.J pr.2.J ∧ pr.1.K ⊆ nd.K ∧ pr.2.K ⊆ nd.K})
    (root : CompactTreeNode ℱ A P) :
    ∀ n : ℕ, (Fin n → Bool) → CompactTreeNode ℱ A P
  | 0, _ => root
  | n + 1, w =>
    let pair := (split (compactTreeAt split root n (fun i : Fin n ↦ w i.castSucc))).1
    if w (Fin.last n) = false then pair.1 else pair.2

/-- **General compact-subcube binary tree continuum lemma**: if every `R ∈ ℱ` (`R ⊆ P`) contains
a compact nonempty `K ∈ ℱ`, `P` injects into `2^ω`, `ℱ` satisfies relative countable avoidance
below `P`, and `A : I → Set Ω` is a disjoint Burstin-additive family of `ℱ`-null sets covering `P`,
then `P` intersects exactly `𝔠`-many members of `A`. -/
theorem card_inter_eq_continuum_of_compact_burstinAdditive {Ω : Type u} {I : Type v}
    [TopologicalSpace Ω] [T2Space Ω]
    {ℱ : Set (Set Ω)} {P : Set Ω} (hP : P ∈ ℱ)
    (hCompact : ∀ R ∈ ℱ, R ⊆ P → ∃ K ∈ ℱ, K ⊆ R ∧ IsCompact K ∧ K.Nonempty)
    {emb : P → (ℕ → Bool)} (hemb : Injective emb)
    (hAvoid : ∀ R ∈ ℱ, R ⊆ P → ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {W ∈ ℱ | W ⊆ R} (B n)) →
      ∃ W ∈ ℱ, W ⊆ R ∧ Disjoint W (⋃ n, B n))
    {A : I → Set Ω} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiBurstinNull {W ∈ ℱ | W ⊆ P} (A i))
    (hadd : IsBurstinAdditive ℱ A)
    (hP_cov : P ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ P).Nonempty} = 𝔠 := by
  classical
  have hle : #{i : I // (A i ∩ P).Nonempty} ≤ 𝔠 := by
    let f : {i : I // (A i ∩ P).Nonempty} → (ℕ → Bool) := fun i ↦ emb ⟨i.2.some, i.2.some_mem.2⟩
    have hf_inj : Injective f := fun i₁ i₂ hEq ↦ by_contra fun hne ↦ by
      have hx : i₁.2.some = i₂.2.some := congrArg (fun z : P ↦ z.1) (hemb hEq)
      exact Set.disjoint_left.mp (hdisj fun h ↦ hne (Subtype.ext h))
        i₁.2.some_mem.1 (hx ▸ i₂.2.some_mem.1)
    have hcard := Cardinal.lift_mk_le'.mpr ⟨⟨f, hf_inj⟩⟩
    rw [mk_nat_bool, Cardinal.lift_continuum] at hcard
    simpa [Cardinal.lift_continuum] using hcard
  have hge : 𝔠 ≤ #{i : I // (A i ∩ P).Nonempty} := by
    obtain ⟨K₀, hK₀_mem, hK₀P, hK₀_comp, hK₀_ne⟩ := hCompact P hP Subset.rfl
    let root : CompactTreeNode ℱ A P :=
      ⟨Set.univ, K₀, hK₀_mem, hK₀P, by simpa using hK₀P.trans hP_cov, hK₀_comp, hK₀_ne⟩
    let sp := compactTreeSplit hdisj hadd hCompact hemb hAvoid hNull
    let node := compactTreeAt sp root
    have hK_step : ∀ (n : ℕ) (w : Fin (n + 1) → Bool),
        (node (n + 1) w).K ⊆ (node n (fun i : Fin n ↦ w i.castSucc)).K := fun n w ↦ by
      dsimp [node, compactTreeAt]; split_ifs
      · exact (sp _).2.2.1
      · exact (sp _).2.2.2
    have hJ_disj : ∀ (n : ℕ) (w : Fin n → Bool),
        Disjoint (node (n + 1) (Fin.snoc w false)).J
          (node (n + 1) (Fin.snoc w true)).J := fun n w ↦ by
      have hcf : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ Bool) w false i.castSucc) = w :=
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) false w i
      have hct : (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ Bool) w true i.castSucc) = w :=
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) true w i
      have hf : Fin.snoc (α := fun _ ↦ Bool) w false (Fin.last n) = false :=
        Fin.snoc_last (α := fun _ ↦ Bool) false w
      have ht : Fin.snoc (α := fun _ ↦ Bool) w true (Fin.last n) = true :=
        Fin.snoc_last (α := fun _ ↦ Bool) true w
      have h1 : node (n + 1) (Fin.snoc w false) = (sp (node n w)).1.1 := by
        dsimp [node, compactTreeAt]; rw [hcf, hf]; rfl
      have h2 : node (n + 1) (Fin.snoc w true) = (sp (node n w)).1.2 := by
        dsimp [node, compactTreeAt]; rw [hct, ht]; rfl
      rw [h1, h2]; exact (sp (node n w)).2.1
    have h_branch_ne : ∀ z : ℕ → Bool,
        (⋂ n : ℕ, (node n (fun i : Fin n ↦ z i.1)).K).Nonempty := fun z ↦
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n ↦ (node n (fun i : Fin n ↦ z i.1)).K)
        (fun n ↦ by simpa using hK_step n (fun i : Fin (n + 1) ↦ z i.1))
        (fun n ↦ (node n (fun i : Fin n ↦ z i.1)).hK_ne)
        (node 0 (fun i : Fin 0 ↦ z i.1)).hK_comp
        (fun n ↦ (node n (fun i : Fin n ↦ z i.1)).hK_comp.isClosed)
    choose y hy using h_branch_ne
    have hy_in_P : ∀ z : ℕ → Bool, y z ∈ P := fun z ↦
      (node 0 (fun i : Fin 0 ↦ z i.1)).hKP (mem_iInter.mp (hy z) 0)
    choose idx hidx using fun z : ℕ → Bool ↦ mem_iUnion.mp (hP_cov (hy_in_P z))
    have hidx_mem_J : ∀ (z : ℕ → Bool) (n : ℕ), idx z ∈ (node n (fun i : Fin n ↦ z i.1)).J :=
      fun z n ↦ by
        obtain ⟨j, hjJ, hyj⟩ := mem_iUnion₂.mp ((node n (fun i : Fin n ↦ z i.1)).hK_cov
          (mem_iInter.mp (hy z) n))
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
    have hcard := Cardinal.lift_mk_le'.mpr
      ⟨⟨(fun z ↦ ⟨idx z, ⟨y z, hidx z, hy_in_P z⟩⟩ : (ℕ → Bool) → {i : I // (A i ∩ P).Nonempty}),
        fun _ _ h ↦ hidx_inj (congrArg Subtype.val h)⟩⟩
    rw [mk_nat_bool, Cardinal.lift_continuum] at hcard
    simpa [Cardinal.lift_continuum] using hcard
  exact le_antisymm hle hge

end BitSplittingAndTree

section GeneralBernsteinUnion

universe u v

private lemma exists_surjective_continuum_of_card_le {α : Type u} [Nonempty α] (hcard : #α ≤ 𝔠) :
    ∃ enum : Cardinal.continuum.{u}.ord.ToType → α, Function.Surjective enum := by
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp (hcard.trans_eq (Cardinal.mk_ord_toType 𝔠).symm)
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

private lemma card_Iio_continuum_ord_lt (α : Cardinal.continuum.{u}.ord.ToType) :
    #{β : Cardinal.continuum.{u}.ord.ToType // β < α} < 𝔠 :=
  (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
    (Cardinal.mk_ord_toType _)

private lemma bernsteinPairStep_exists {Ω S : Type u} (A' : S → Set Ω)
    {𝒬 : Type u} (enum : Cardinal.continuum.{u}.ord.ToType → 𝒬) (setOf𝒬 : 𝒬 → Set Ω)
    (hcard_meet : ∀ q : 𝒬, #{s : S // (A' s ∩ setOf𝒬 q).Nonempty} = 𝔠)
    (α : Cardinal.continuum.{u}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{u}.ord.ToType, β < α → S × S) :
    let U : Set S :=
      range (fun β : {β // β < α} ↦ (prev β.1 β.2).1) ∪
      range (fun β : {β // β < α} ↦ (prev β.1 β.2).2)
    let M : Set S := {s : S | (A' s ∩ setOf𝒬 (enum α)).Nonempty}
    ∃ x ∈ M \ U, ∃ y ∈ M \ U, x ≠ y := by
  classical
  let ι := {β : Cardinal.continuum.{u}.ord.ToType // β < α}
  let U : Set S := range (fun β : ι ↦ (prev β.1 β.2).1) ∪ range (fun β : ι ↦ (prev β.1 β.2).2)
  let M : Set S := {s : S | (A' s ∩ setOf𝒬 (enum α)).Nonempty}
  have hι : #ι < 𝔠 := card_Iio_continuum_ord_lt α
  have hU : #U < 𝔠 := (Cardinal.mk_union_le _ _).trans_lt
    ((add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hι hι))
  have hdiff_inf : (M \ U).Infinite := fun hfin ↦ by
    have : Finite (M \ U : Set S) := hfin.to_subtype
    have hdiff_lt : #(M \ U : Set S) < 𝔠 :=
      (Cardinal.lt_aleph0_of_finite _).trans_le Cardinal.aleph0_le_continuum
    have hM_lt : #M < 𝔠 := by
      rw [← Set.inter_union_sdiff M U]
      exact (Cardinal.mk_union_le _ _).trans_lt
        ((add_le_add (Cardinal.mk_le_mk_of_subset inter_subset_right) le_rfl).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hU hdiff_lt))
    exact hM_lt.ne (hcard_meet (enum α))
  exact hdiff_inf.nontrivial

/-- **General Bernstein transfinite union theorem**: if a pairwise disjoint Burstin-additive family
`A : I → Set Ω` has the property that every `P ∈ ℱ'` has at most `𝔠` submembers in `ℱ'` and every
`Q ∈ ℱ'` covered by `⋃ i, A i` meets `𝔠`-many members of `A`, then `⋃ i, A i` is `ℱ'`-null. -/
theorem isMarczewskiBurstinNull_iUnion_of_card_le_continuum {Ω : Type u} {I : Type v}
    {ℱ' : Set (Set Ω)}
    (hcard_sub : ∀ P ∈ ℱ', #({Q : Set Ω // Q ∈ ℱ' ∧ Q ⊆ P}) ≤ 𝔠)
    {A : I → Set Ω} (hdisj : Pairwise (Disjoint on A)) (hadd : IsBurstinAdditive ℱ' A)
    (hcard_inter : ∀ Q ∈ ℱ', Q ⊆ ⋃ i : I, A i → #{i : I // (A i ∩ Q).Nonempty} = 𝔠) :
    IsMarczewskiBurstinNull ℱ' (⋃ i : I, A i) := by
  classical
  by_contra hnot_null
  have hmeas := hadd Set.univ
  rw [show (⋃ i ∈ (Set.univ : Set I), A i) = ⋃ i : I, A i by simp] at hmeas
  rw [isMarczewskiBurstinNull_iff_disjoint] at hnot_null; push Not at hnot_null
  obtain ⟨P₀, hP₀, hnot_disj⟩ := hnot_null
  obtain ⟨P, hP, hPP₀, hP_sub | hP_disj⟩ :=
    (isMarczewskiBurstin_iff_subset_or_disjoint.mp hmeas) P₀ hP₀
  swap; · exact False.elim (hnot_disj P hP hPP₀ hP_disj)
  let Idx := {i : I // (A i ∩ P).Nonempty}
  choose pt_val pt_spec using fun j : Idx ↦ j.2
  have hpt_inj : Injective pt_val := fun j₁ j₂ hEq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj fun h ↦ hne (Subtype.ext h))
      (pt_spec j₁).1 (hEq ▸ (pt_spec j₂).1)
  let S : Set Ω := range pt_val
  let eIdxS : Idx ≃ S := Equiv.ofBijective (fun j ↦ ⟨pt_val j, mem_range_self j⟩)
    ⟨fun _ _ hEq ↦ hpt_inj (congrArg Subtype.val hEq),
     by rintro ⟨_, ⟨j, rfl⟩⟩; exact ⟨j, rfl⟩⟩
  let idxOfS : S → I := fun s ↦ (eIdxS.symm s).1
  have hidxOfS_inj : Injective idxOfS := fun _ _ hEq ↦ eIdxS.symm.injective (Subtype.ext hEq)
  let A' : S → Set Ω := fun s ↦ A (idxOfS s)
  let 𝒬 := {Q : Set Ω // Q ∈ ℱ' ∧ Q ⊆ P}
  have h𝒬_ne : Nonempty 𝒬 := ⟨⟨P, hP, Subset.rfl⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_continuum_of_card_le (hcard_sub P hP)
  have hcard_meet : ∀ q : 𝒬, #{s : S // (A' s ∩ q.1).Nonempty} = 𝔠 := fun q ↦ by
    let mapToI : {s : S // (A' s ∩ q.1).Nonempty} → {i : I // (A i ∩ q.1).Nonempty} :=
      fun s ↦ ⟨idxOfS s.1, s.2⟩
    have hmap_bij : Bijective mapToI :=
      ⟨fun _ _ hEq ↦ Subtype.ext (hidxOfS_inj (congrArg (fun x : {i : I // (A i ∩ q.1).Nonempty} ↦
          x.1) hEq)),
       by rintro ⟨i, x, hxA, hxq⟩
          let j : Idx := ⟨i, ⟨x, hxA, q.2.2 hxq⟩⟩
          have hs_eq : idxOfS (eIdxS j) = i := by simp [idxOfS, j]
          exact ⟨⟨eIdxS j, ⟨x, (show x ∈ A (idxOfS (eIdxS j)) by rw [hs_eq]; exact hxA), hxq⟩⟩,
            Subtype.ext hs_eq⟩⟩
    have hmk_eq := Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective mapToI hmap_bij⟩
    rw [hcard_inter q.1 q.2.1 (q.2.2.trans hP_sub), Cardinal.lift_continuum.{u, v}] at hmk_eq
    exact le_antisymm
      (by rw [← Cardinal.lift_le.{v, u}, hmk_eq, Cardinal.lift_continuum])
      (by rw [← Cardinal.lift_le.{v, u}, hmk_eq, Cardinal.lift_continuum])
  let step : ∀ α : Cardinal.continuum.{u}.ord.ToType,
      (∀ β : Cardinal.continuum.{u}.ord.ToType, β < α → S × S) → S × S := fun α prev ↦
    let hex := bernsteinPairStep_exists A' enum Subtype.val hcard_meet α prev
    (hex.choose, hex.choose_spec.2.choose)
  let pairs : Cardinal.continuum.{u}.ord.ToType → S × S := WellFoundedLT.fix step
  have hpairs_eq : ∀ α, pairs α = step α (fun β _ ↦ pairs β) := WellFoundedLT.fix_eq step
  let U_at (α : Cardinal.continuum.{u}.ord.ToType) :=
    range (fun β : {β // β < α} ↦ (pairs β.1).1) ∪
    range (fun β : {β // β < α} ↦ (pairs β.1).2)
  have hpairs_prop : ∀ α,
      ((pairs α).1 ∈ {s : S | (A' s ∩ (enum α).1).Nonempty} \ U_at α) ∧
      ((pairs α).2 ∈ {s : S | (A' s ∩ (enum α).1).Nonempty} \ U_at α) ∧
      (pairs α).1 ≠ (pairs α).2 := fun α ↦ by
    have hsp := (bernsteinPairStep_exists A' enum Subtype.val hcard_meet α
      (fun β _ ↦ pairs β)).choose_spec
    have hsp2 := hsp.2.choose_spec
    simpa [hpairs_eq α, step, U_at] using And.intro hsp.1 (And.intro hsp2.1 hsp2.2)
  let K₁ : Set S := range (fun α ↦ (pairs α).1)
  have h_snd_not_K₁ : ∀ α, (pairs α).2 ∉ K₁ := fun α ⟨β, hβ⟩ ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact (hpairs_prop β).1.2 (Or.inr ⟨⟨α, hlt⟩, hβ.symm⟩)
    · exact (hpairs_prop α).2.2 hβ
    · exact (hpairs_prop α).2.1.2 (Or.inl ⟨⟨β, hgt⟩, hβ⟩)
  obtain ⟨Q, hQ, hQP, hQ_sub | hQ_disj⟩ :=
    (isMarczewskiBurstin_iff_subset_or_disjoint.mp (hadd (idxOfS '' K₁))) P hP
  · obtain ⟨α, hα⟩ := henum ⟨Q, hQ, hQP⟩
    have hm := (hpairs_prop α).2.1.1; rw [hα] at hm
    obtain ⟨x, hxA', hxQ⟩ := hm
    obtain ⟨i, ⟨s, hsK₁, rfl⟩, hxi⟩ := mem_iUnion₂.mp (hQ_sub hxQ)
    refine Set.disjoint_left.mp (hdisj (hidxOfS_inj.ne ?_)) hxA' hxi
    intro hEq; rw [← hEq] at hsK₁; exact h_snd_not_K₁ α hsK₁
  · obtain ⟨α, hα⟩ := henum ⟨Q, hQ, hQP⟩
    have hm := (hpairs_prop α).1.1; rw [hα] at hm
    obtain ⟨x, hxA', hxQ⟩ := hm
    exact Set.disjoint_left.mp hQ_disj hxQ
      (mem_iUnion₂.mpr ⟨_, ⟨(pairs α).1, ⟨α, rfl⟩, rfl⟩, hxA'⟩)

private lemma card_subcubes_le_continuum_of_isClosed {Ω : Type u} [TopologicalSpace Ω]
    [SecondCountableTopology Ω] {ℱ : Set (Set Ω)} (hClosed : ∀ Q ∈ ℱ, IsClosed Q) (P : Set Ω) :
    #({Q : Set Ω // Q ∈ ℱ ∧ Q ⊆ P}) ≤ 𝔠 := by
  let g : {Q : Set Ω // Q ∈ ℱ ∧ Q ⊆ P} → {F : Set Ω | IsClosed F} :=
    fun Q ↦ ⟨Q.1, hClosed Q.1 Q.2.1⟩
  have hg_inj : Injective g :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {F : Set Ω | IsClosed F} ↦ x.1) h)
  exact (Cardinal.mk_le_of_injective hg_inj).trans (Descriptive.card_isClosed_le_continuum Ω)

/-- Convenience wrapper for `isMarczewskiBurstinNull_iUnion_of_card_le_continuum` when all members
of `ℱ'` are closed in a second-countable topological space. -/
theorem isMarczewskiBurstinNull_iUnion_of_secondCountable_isClosed {Ω : Type u} {I : Type v}
    [TopologicalSpace Ω] [SecondCountableTopology Ω]
    {ℱ' : Set (Set Ω)} (hClosed : ∀ Q ∈ ℱ', IsClosed Q)
    {A : I → Set Ω} (hdisj : Pairwise (Disjoint on A)) (hadd : IsBurstinAdditive ℱ' A)
    (hcard_inter : ∀ Q ∈ ℱ', Q ⊆ ⋃ i : I, A i → #{i : I // (A i ∩ Q).Nonempty} = 𝔠) :
    IsMarczewskiBurstinNull ℱ' (⋃ i : I, A i) :=
  isMarczewskiBurstinNull_iUnion_of_card_le_continuum
    (fun P _ ↦ card_subcubes_le_continuum_of_isClosed hClosed P) hdisj hadd hcard_inter

/-- Subcube-relative version of `isMarczewskiBurstinNull_iUnion_of_card_le_continuum` on
`{Q ∈ ℱ | Q ⊆ P₀}`. -/
theorem isMarczewskiBurstinNull_subcubes_iUnion_of_card_le_continuum {Ω : Type u} {I : Type v}
    {ℱ : Set (Set Ω)} {P₀ : Set Ω}
    (hcard_sub : ∀ P ∈ ℱ, P ⊆ P₀ → #({Q : Set Ω // Q ∈ ℱ ∧ Q ⊆ P}) ≤ 𝔠)
    {A : I → Set Ω} (hdisj : Pairwise (Disjoint on A)) (hadd : IsBurstinAdditive ℱ A)
    (hcard_inter : ∀ Q ∈ ℱ, Q ⊆ P₀ → Q ⊆ ⋃ i : I, A i → #{i : I // (A i ∩ Q).Nonempty} = 𝔠) :
    IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P₀} (⋃ i : I, A i) :=
  isMarczewskiBurstinNull_iUnion_of_card_le_continuum
    (ℱ' := {Q ∈ ℱ | Q ⊆ P₀})
    (fun P ⟨hP, hPP₀⟩ ↦
      (Cardinal.mk_le_of_injective (f := fun Q : {Q : Set Ω // Q ∈ {R ∈ ℱ | R ⊆ P₀} ∧ Q ⊆ P} ↦
        (⟨Q.1, Q.2.1.1, Q.2.2⟩ : {Q : Set Ω // Q ∈ ℱ ∧ Q ⊆ P}))
        fun _ _ h ↦ Subtype.ext (congrArg (fun x : {Q : Set Ω // Q ∈ ℱ ∧ Q ⊆ P} ↦ x.1) h)).trans
        (hcard_sub P hP hPP₀))
    hdisj (hadd.subcubes P₀) fun Q ⟨hQ, hQP₀⟩ hQ_cov ↦ hcard_inter Q hQ hQP₀ hQ_cov

end GeneralBernsteinUnion

section ConcreteApplications

universe u v

private lemma exists_injective_nat_bool_of_polish_pi {d : ℕ∞} {X : CubeIdx d → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)] :
    ∃ emb : (∀ m, X m) → (ℕ → Bool), Injective emb := by
  have : ∀ m, SecondCountableTopology (X m) := fun _ ↦ inferInstance
  have : ∀ m, T0Space (X m) := fun _ ↦ inferInstance
  have hcard : Cardinal.lift.{0, u} #(∀ m, X m) ≤ Cardinal.lift.{u, 0} #(ℕ → Bool) := by
    rw [mk_nat_bool, Cardinal.lift_continuum, ← Cardinal.lift_continuum.{0, u}]
    exact Cardinal.lift_le.mpr (TauCeti.mk_le_continuum_of_secondCountableTopology (∀ m, X m))
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hcard
  exact ⟨f, f.injective⟩

private lemma exists_compact_perfectCube_subset {d : ℕ∞} {X : CubeIdx d → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {R : Set (∀ m, X m)} (hR : R ∈ perfectCubes d X) :
    ∃ K ∈ perfectCubes d X, K ⊆ R ∧ IsCompact K ∧ K.Nonempty := by
  let _ := fun m ↦ TopologicalSpace.upgradeIsCompletelyMetrizable (X m)
  rw [mem_perfectCubes_iff, isPerfectCube_iff] at hR
  rcases hR with ⟨F, hF, rfl⟩
  choose K hK using fun m ↦
    exists_isCompact_perfect_nonempty_ediam_le (hF m).1 (hF m).2 (one_pos : (0 : ℝ≥0∞) < 1)
  refine ⟨Set.univ.pi K, ?_, Set.pi_mono fun m _ ↦ (hK m).1,
    isCompact_univ_pi fun m ↦ (hK m).2.1, Set.univ_pi_nonempty_iff.mpr fun m ↦ (hK m).2.2.2.1⟩
  rw [mem_perfectCubes_iff, isPerfectCube_iff]
  exact ⟨K, fun m ↦ ⟨(hK m).2.2.1, (hK m).2.2.2.1⟩, rfl⟩

private lemma card_inter_perfectCube_sub {d : ℕ∞} {X : CubeIdx d → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {I : Type v} {A : I → Set (∀ m, X m)} (hdisj : Pairwise (Disjoint on A))
    {P : Set (∀ m, X m)} (hP : P ∈ perfectCubes d X)
    (hNull : ∀ i : I, IsMarczewskiBurstinNull {W ∈ perfectCubes d X | W ⊆ P} (A i))
    (hadd : IsMarczewskiSAdditive A) (hP_cov : P ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ P).Nonempty} = 𝔠 := by
  obtain ⟨emb, hemb⟩ := exists_injective_nat_bool_of_polish_pi (d := d) (X := X)
  exact card_inter_eq_continuum_of_compact_burstinAdditive hP
    (fun _ hR _ ↦ exists_compact_perfectCube_subset hR) (fun _ _ h ↦ Subtype.ext (hemb h))
    (fun _ hR _ _ hB ↦ exists_perfectCube_subset_disjoint_iUnion hR hB) hdisj hNull hadd hP_cov

private lemma card_inter_silverCube_sub {d : ℕ∞} {I : Type v}
    {A : I → Set (CubeIdx d → (ℕ → Bool))} (hdisj : Pairwise (Disjoint on A))
    {P : Set (CubeIdx d → (ℕ → Bool))} (hP : P ∈ silverCubes d)
    (hNull : ∀ i : I, IsMarczewskiBurstinNull {W ∈ silverCubes d | W ⊆ P} (A i))
    (hadd : IsMarczewskiVAdditive A) (hP_cov : P ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ P).Nonempty} = 𝔠 := by
  have : PolishSpace (ℕ → Bool) := TauCeti.polishSpace_pi_of_discreteTopology
  obtain ⟨emb, hemb⟩ := exists_injective_nat_bool_of_polish_pi (d := d) (X := fun _ ↦ ℕ → Bool)
  exact card_inter_eq_continuum_of_compact_burstinAdditive hP
    (fun R hR _ ↦ let hR' := mem_silverCubes_iff.mp hR
      ⟨R, hR, Subset.rfl, hR'.isClosed.isCompact, hR'.nonempty⟩)
    (fun _ _ h ↦ Subtype.ext (hemb h))
    (fun _ hR _ B hB ↦ exists_silverCube_subset_disjoint_iUnion hR hB) hdisj hNull hadd hP_cov

private lemma subcubes_null_mono {Ω : Type u} {ℱ : Set (Set Ω)} {P₀ Q A : Set Ω} (hQP₀ : Q ⊆ P₀)
    (hNull : IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ P₀} A) :
    IsMarczewskiBurstinNull {W ∈ ℱ | W ⊆ Q} A :=
  isMarczewskiBurstinNull_subcubes_iff.mpr fun R hR hRQ ↦
    (isMarczewskiBurstinNull_subcubes_iff.mp hNull) R hR (hRQ.trans hQP₀)

/-- **Repaired Lemma 1 (perfect $d$-cubes)**: if $\{A_i \colon i \in I\} \subseteq s^d_0$ is a
pairwise disjoint $(s^d)$-additive family in a countable product of Polish spaces and
$P \in \mathrm{perfectCubes}(d, X)$ is covered by $\bigcup_{i \in I} A_i$, then
$|\{i \in I \colon A_i \cap P \neq \emptyset\}| = \mathfrak{c}$. -/
theorem card_inter_perfectCube_eq_continuum_of_disjoint_s_additive {d : ℕ∞}
    {X : CubeIdx d → Type u} [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {I : Type v} {A : I → Set (∀ m, X m)} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiSNull (A i)) (hadd : IsMarczewskiSAdditive A)
    {P : Set (∀ m, X m)} (hP : P ∈ perfectCubes d X) (hP_cov : P ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ P).Nonempty} = 𝔠 :=
  card_inter_perfectCube_sub hdisj hP (fun i ↦ (hNull i).subcubes P) hadd hP_cov

private lemma unit_univ_disjoint_additive_card_ne {Ω : Type u} (ℱ : Set (Set Ω))
    (x₀ : Ω) (hUniv : (Set.univ : Set Ω) ∈ ℱ) :
    ∃ (A : Unit → Set Ω) (P : Set Ω),
      Pairwise (Disjoint on A) ∧ IsBurstinAdditive ℱ A ∧ P ∈ ℱ ∧ P ⊆ ⋃ i, A i ∧
      #{i : Unit // (A i ∩ P).Nonempty} = 1 ∧ #{i : Unit // (A i ∩ P).Nonempty} ≠ 𝔠 := by
  let A : Unit → Set Ω := fun _ ↦ Set.univ
  have hadd : IsBurstinAdditive ℱ A := fun J ↦ by
    rcases J.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simpa using isMarczewskiBurstin_empty ℱ
    · have heq : (⋃ i ∈ J, A i) = Set.univ := by
        ext x; simp only [mem_iUnion, A, mem_univ, iff_true]; exact ⟨u, hu, trivial⟩
      rw [heq]; exact isMarczewskiBurstin_univ ℱ
  have hcard : #{i : Unit // (A i ∩ Set.univ).Nonempty} = 1 := by
    let e : {i : Unit // (A i ∩ Set.univ).Nonempty} ≃ Unit :=
      ⟨fun i ↦ i.1, fun u ↦ ⟨u, ⟨x₀, trivial, trivial⟩⟩,
        fun _ ↦ Subtype.ext (Subsingleton.elim _ _), fun u ↦ Subsingleton.elim _ u⟩
    rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_unit, Nat.cast_one]
  refine ⟨A, Set.univ, fun _ _ h ↦ False.elim (h (Subsingleton.elim _ _)), hadd, hUniv,
    fun x _ ↦ mem_iUnion.mpr ⟨(), mem_univ x⟩, hcard, ?_⟩
  rw [hcard]; exact (Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_le_continuum).ne

/-- **Counterexample to the literal formulation of Lemma 1**: omitting the hypothesis
$\mathcal{A} \subseteq s^d_0$, the singleton family $A_{()} = \mathbb{R}^d$ is disjoint and
$(s^d)$-additive and covers the perfect $d$-cube $P = \mathbb{R}^d$, yet meets $P$ in only
$1 \neq \mathfrak{c}$ index. -/
theorem exists_disjoint_isMarczewskiSAdditive_card_ne_continuum (d : ℕ∞) :
    ∃ (A : Unit → Set (CubeIdx d → ℝ)) (P : Set (CubeIdx d → ℝ)),
      Pairwise (Disjoint on A) ∧ IsMarczewskiSAdditive A ∧
      P ∈ perfectCubes d (fun _ ↦ ℝ) ∧ P ⊆ ⋃ i, A i ∧
      #{i : Unit // (A i ∩ P).Nonempty} = 1 ∧
      #{i : Unit // (A i ∩ P).Nonempty} ≠ 𝔠 :=
  unit_univ_disjoint_additive_card_ne (perfectCubes d (fun _ ↦ ℝ)) (fun _ ↦ 0)
    (mem_perfectCubes_iff.mpr (isPerfectCube_univ (d := d) (X := fun _ ↦ ℝ)))

/-- **Repaired Corollary 1 (Silver $d$-cubes)**: if $\{A_i \colon i \in I\} \subseteq v^d_0$ is a
pairwise disjoint $(v^d)$-additive family and $P \in \mathrm{silverCubes}(d)$ is covered by
$\bigcup_{i \in I} A_i$, then $|\{i \in I \colon A_i \cap P \neq \emptyset\}| = \mathfrak{c}$.
-/
theorem card_inter_silverCube_eq_continuum_of_disjoint_v_additive {d : ℕ∞} {I : Type v}
    {A : I → Set (CubeIdx d → (ℕ → Bool))} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiVNull (A i)) (hadd : IsMarczewskiVAdditive A)
    {P : Set (CubeIdx d → (ℕ → Bool))} (hP : P ∈ silverCubes d) (hP_cov : P ⊆ ⋃ i : I, A i) :
    #{i : I // (A i ∩ P).Nonempty} = 𝔠 :=
  card_inter_silverCube_sub hdisj hP (fun i ↦ (hNull i).subcubes P) hadd hP_cov

/-- **Counterexample to the literal formulation of Corollary 1**: omitting the hypothesis
$\mathcal{A} \subseteq v^d_0$, the singleton family $A_{()} = (2^\omega)^d$ is disjoint and
$(v^d)$-additive and covers the Silver $d$-cube $P = (2^\omega)^d$, yet meets $P$ in only
$1 \neq \mathfrak{c}$ index. -/
theorem exists_disjoint_isMarczewskiVAdditive_card_ne_continuum (d : ℕ∞) :
    ∃ (A : Unit → Set (CubeIdx d → (ℕ → Bool))) (P : Set (CubeIdx d → (ℕ → Bool))),
      Pairwise (Disjoint on A) ∧ IsMarczewskiVAdditive A ∧
      P ∈ silverCubes d ∧ P ⊆ ⋃ i, A i ∧
      #{i : Unit // (A i ∩ P).Nonempty} = 1 ∧
      #{i : Unit // (A i ∩ P).Nonempty} ≠ 𝔠 :=
  unit_univ_disjoint_additive_card_ne (silverCubes d) (fun _ _ ↦ false)
    (mem_silverCubes_iff.mpr (isSilverCube_univ d))

/-- **Bernstein union theorem for $(s^d)$**: in any countable product of Polish spaces, the union
of a pairwise disjoint $(s^d)$-additive family of $(s^d_0)$-null sets is in $(s^d_0)$. -/
theorem isMarczewskiSNull_iUnion_of_disjoint_s_additive {d : ℕ∞}
    {X : CubeIdx d → Type u} [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {I : Type v} {A : I → Set (∀ m, X m)} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiSNull (A i)) (hadd : IsMarczewskiSAdditive A) :
    IsMarczewskiSNull (⋃ i : I, A i) :=
  isMarczewskiBurstinNull_iUnion_of_secondCountable_isClosed
    (fun _ hQ ↦ (mem_perfectCubes_iff.mp hQ).isClosed) hdisj hadd
    fun _ hQ hQ_cov ↦
      card_inter_perfectCube_eq_continuum_of_disjoint_s_additive hdisj hNull hadd hQ hQ_cov

/-- **Subcube-relative Bernstein union theorem for $(s^d)$**: relative to subcubes of a fixed
perfect $d$-cube $P_0$, the union of a pairwise disjoint $(s^d)$-additive family of subcube-null
sets is subcube-null inside $P_0$. -/
theorem isMarczewskiSNull_subcubes_iUnion_of_disjoint_s_additive {d : ℕ∞}
    {X : CubeIdx d → Type u} [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {P₀ : Set (∀ m, X m)} {I : Type v} {A : I → Set (∀ m, X m)}
    (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiBurstinNull {Q ∈ perfectCubes d X | Q ⊆ P₀} (A i))
    (hadd : IsMarczewskiSAdditive A) :
    IsMarczewskiBurstinNull {Q ∈ perfectCubes d X | Q ⊆ P₀} (⋃ i : I, A i) :=
  isMarczewskiBurstinNull_subcubes_iUnion_of_card_le_continuum
    (fun P _ _ ↦ card_subcubes_le_continuum_of_isClosed
      (fun _ hQ ↦ (mem_perfectCubes_iff.mp hQ).isClosed) P)
    hdisj hadd fun _ hQ hQP₀ hQ_cov ↦
      card_inter_perfectCube_sub hdisj hQ (fun i ↦ subcubes_null_mono hQP₀ (hNull i)) hadd hQ_cov

/-- **Bernstein union theorem for $(v^d)$**: the union of a pairwise disjoint $(v^d)$-additive
family of $(v^d_0)$-null sets is in $(v^d_0)$. -/
theorem isMarczewskiVNull_iUnion_of_disjoint_v_additive {d : ℕ∞} {I : Type v}
    {A : I → Set (CubeIdx d → (ℕ → Bool))} (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiVNull (A i)) (hadd : IsMarczewskiVAdditive A) :
    IsMarczewskiVNull (⋃ i : I, A i) :=
  isMarczewskiBurstinNull_iUnion_of_secondCountable_isClosed
    (fun _ hQ ↦ (mem_silverCubes_iff.mp hQ).isClosed) hdisj hadd
    fun _ hQ hQ_cov ↦
      card_inter_silverCube_eq_continuum_of_disjoint_v_additive hdisj hNull hadd hQ hQ_cov

/-- **Subcube-relative Bernstein union theorem for $(v^d)$**: relative to subcubes of a fixed
Silver $d$-cube $P_0$, the union of a pairwise disjoint $(v^d)$-additive family of subcube-null sets
is subcube-null inside $P_0$. -/
theorem isMarczewskiVNull_subcubes_iUnion_of_disjoint_v_additive {d : ℕ∞}
    {P₀ : Set (CubeIdx d → (ℕ → Bool))} {I : Type v} {A : I → Set (CubeIdx d → (ℕ → Bool))}
    (hdisj : Pairwise (Disjoint on A))
    (hNull : ∀ i : I, IsMarczewskiBurstinNull {Q ∈ silverCubes d | Q ⊆ P₀} (A i))
    (hadd : IsMarczewskiVAdditive A) :
    IsMarczewskiBurstinNull {Q ∈ silverCubes d | Q ⊆ P₀} (⋃ i : I, A i) :=
  isMarczewskiBurstinNull_subcubes_iUnion_of_card_le_continuum
    (fun P _ _ ↦ card_subcubes_le_continuum_of_isClosed
      (fun _ hQ ↦ (mem_silverCubes_iff.mp hQ).isClosed) P)
    hdisj hadd fun _ hQ hQP₀ hQ_cov ↦
      card_inter_silverCube_sub hdisj hQ (fun i ↦ subcubes_null_mono hQP₀ (hNull i)) hadd hQ_cov

end ConcreteApplications

end Papers.arxiv_2506_06458

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.TreeModel

/-!
# The Languages $L_{\mathbb{T}}$ and $L_{\mathbb{T}}^-$ and the Partial Embedding Lemma

This module formalizes the first half of Section 4 Part 1 (`cantor_robinson.tex`, lines 1709–1857)
for Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with pairing"*
(`arXiv:2509.15191v1`):

1. **`Good` maps and the languages $L_{\mathbb{T}}^-$ and $L_{\mathbb{T}}$**
   (`cantor_robinson.tex`, lines 1709–1730): `IsDZero`, `IsGoodOn`, `LTMinusRel`, `ltMinusLang`,
   `LTFunc`, `ltLang`, and homomorphism/embedding/isomorphism predicates `IsLTMinusHomOn`,
   `IsLTMinusEmbeddingOn`, `IsLTHomOn`, `IsLTEmbeddingOn`, `IsLTIsoOn`.
2. **Partial embedding lemma** (`cantor_robinson.tex`, lines 1737–1857):
   `IsPartialRobEmbeddingOn`, `extendToMModel`, and `partialEmbedding_of_good_ltEmbedding`,
   showing that extending any `Good` $L_{\mathbb{T}}$-embedding on an
   $\mathrm{S}^{\mathcal{M}}$-closed subset $X \subseteq \mathbb{T}$ by the identity on $\mathbb{N}$
   yields a partial `robinsonLang`-embedding of $X \cup \mathbb{N}$ into $\mathcal{M}$.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Zero-row predicate `IsDZero` and `Good` maps -/

/-- Predicate asserting that `w : ↥TSet` lies in the zero-th row
$\{\mathsf{d}^m_0 \mid m \in \mathbb{Z}\}$. -/
def IsDZero (w : ↥TSet) : Prop :=
  ∃ m : ℤ, w.1 = dConst 0 m

theorem isDZero_def (w : ↥TSet) : IsDZero w = (∃ m : ℤ, w.1 = dConst 0 m) := by rfl

@[simp]
theorem isDZero_dConst_iff (n : ℕ) (m : ℤ) :
    IsDZero ⟨dConst n m, dConst_mem_TSet n m⟩ ↔ n = 0 := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hn ↦ ⟨m, congrArg (fun k ↦ dConst k m) hn⟩⟩
  rw [dConst_inj] at hr; exact hr.1

@[simp]
theorem not_isDZero_bPair (g₀ g₁ : ↥TSet) :
    ¬ IsDZero ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ := by
  rintro ⟨m, hm⟩; exact bPair_ne_dConst g₀.1 g₁.1 0 m hm

@[simp]
theorem isDZero_tSucc_iff (w : ↥TSet) : IsDZero (tSucc w) ↔ IsDZero w := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have heq := congrArg tPred (Subtype.ext hm : tSucc w = ⟨dConst 0 m, dConst_mem_TSet 0 m⟩)
    rw [tPred_tSucc, tPred_dConst] at heq
    exact ⟨m - 1, congrArg Subtype.val heq⟩
  · have heq : w = ⟨dConst 0 m, dConst_mem_TSet 0 m⟩ := Subtype.ext hm
    rw [heq, tSucc_dConst]
    exact ⟨m + 1, rfl⟩

@[simp]
theorem isDZero_tSuccZ_iff (r : ℤ) (w : ↥TSet) : IsDZero (tSuccZ r w) ↔ IsDZero w := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have heq := congrArg (tSuccZ (-r))
      (Subtype.ext hm : tSuccZ r w = ⟨dConst 0 m, dConst_mem_TSet 0 m⟩)
    rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero, tSuccZ_dConst] at heq
    exact ⟨m + -r, congrArg Subtype.val heq⟩
  · have heq : w = ⟨dConst 0 m, dConst_mem_TSet 0 m⟩ := Subtype.ext hm
    rw [heq, tSuccZ_dConst]
    exact ⟨m + r, rfl⟩

/-- A map `F` on `X ⊆ ↥TSet` is `Good` (`cantor_robinson.tex`, lines 1711–1715) if:
(1) `F w ≠ w` implies neither `w` nor `F w` belongs to $\{\mathsf{d}^m_0 : m \in \mathbb{Z}\}$, and
(2) `tChi (F w) = tChi w` for all `w ∈ X`. -/
def IsGoodOn (X : Set ↥TSet) (F : ↥TSet → ↥TSet) : Prop :=
  (∀ w ∈ X, F w ≠ w → ¬ IsDZero w ∧ ¬ IsDZero (F w)) ∧
  ∀ w ∈ X, tChi (F w) = tChi w

theorem isGoodOn_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet} :
    IsGoodOn X F ↔
      (∀ w ∈ X, F w ≠ w → ¬ IsDZero w ∧ ¬ IsDZero (F w)) ∧
      ∀ w ∈ X, tChi (F w) = tChi w := by rfl

theorem IsGoodOn.not_isDZero_of_ne {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsGoodOn X F)
    {w : ↥TSet} (hw : w ∈ X) (hne : F w ≠ w) : ¬ IsDZero w ∧ ¬ IsDZero (F w) :=
  hF.1 w hw hne

theorem IsGoodOn.tChi_eq {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsGoodOn X F)
    {w : ↥TSet} (hw : w ∈ X) : tChi (F w) = tChi w :=
  hF.2 w hw

theorem IsGoodOn.mono {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hsub : Y ⊆ X) (hF : IsGoodOn X F) : IsGoodOn Y F :=
  ⟨fun w hw hne ↦ hF.1 w (hsub hw) hne, fun w hw ↦ hF.2 w (hsub hw)⟩

theorem IsGoodOn.id (X : Set ↥TSet) : IsGoodOn X id :=
  ⟨fun _ _ hne ↦ absurd rfl hne, fun _ _ ↦ rfl⟩

theorem IsGoodOn.fixes_dZero {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsGoodOn X F)
    {w : ↥TSet} (hw : w ∈ X) (hd : IsDZero w) : F w = w := by
  by_contra hne
  exact (hF.1 w hw hne).1 hd

theorem IsGoodOn.eq_of_isDZero_image {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsGoodOn X F)
    {w : ↥TSet} (hw : w ∈ X) (hd : IsDZero (F w)) : F w = w := by
  by_contra hne
  exact (hF.1 w hw hne).2 hd

theorem IsGoodOn.comp {X Y : Set ↥TSet} {F G : ↥TSet → ↥TSet}
    (hF : IsGoodOn X F) (hG : IsGoodOn Y G) (hmap : ∀ w ∈ X, F w ∈ Y) :
    IsGoodOn X (fun w ↦ G (F w)) := by
  refine ⟨fun w hw hne ↦ ?_, fun w hw ↦ (hG.2 (F w) (hmap w hw)).trans (hF.2 w hw)⟩
  dsimp only at hne ⊢
  by_cases hFw : F w = w
  · rw [hFw] at hne ⊢
    exact hG.1 w (hFw ▸ hmap w hw) hne
  · by_cases hGFw : G (F w) = F w
    · rw [hGFw]
      exact hF.1 w hw hFw
    · exact ⟨(hF.1 w hw hFw).1, (hG.1 (F w) (hmap w hw) hGFw).2⟩

theorem IsGoodOn.symm_of_invOn {X Y : Set ↥TSet} {F G : ↥TSet → ↥TSet}
    (hF : IsGoodOn X F) (hG_mem : ∀ y ∈ Y, G y ∈ X) (hFG : ∀ y ∈ Y, F (G y) = y) :
    IsGoodOn Y G := by
  refine ⟨fun y hy hne ↦ ?_, fun y hy ↦ ?_⟩
  · have hFGy : F (G y) = y := hFG y hy
    have hFne : F (G y) ≠ G y := fun h ↦ hne (hFGy ▸ h).symm
    have hd := hF.1 (G y) (hG_mem y hy) hFne
    exact ⟨hFGy ▸ hd.2, hd.1⟩
  · calc
      tChi (G y) = tChi (F (G y)) := (hF.2 (G y) (hG_mem y hy)).symm
      _ = tChi y := by rw [hFG y hy]

/-! ### The languages $L_{\mathbb{T}}^-$ and $L_{\mathbb{T}}$ and structure maps -/

/-- Relation symbols of the successor-free tree structure language $L_{\mathbb{T}}^-$
(`cantor_robinson.tex`, lines 1727–1729, 2112): the graph of pairing, the graphs of
$\mathcal{A}_{k+2}$ ($k \in \mathbb{N}$), and the graphs of $\mathcal{R}_m$
($m \in \mathbb{Z}$). -/
inductive LTMinusRel : ℕ → Type
  | pair : LTMinusRel 3
  | aRel (k : ℕ) : LTMinusRel 2
  | rRel (m : ℤ) : LTMinusRel 2
  deriving DecidableEq

/-- Function symbol of $L_{\mathbb{T}}$: unary successor $\mathrm{S}$. -/
inductive LTFunc : ℕ → Type
  | succ : LTFunc 1
  deriving DecidableEq

/-- The relational language $L_{\mathbb{T}}^- = L_{\mathbb{T}} \setminus \{\mathrm{S}\}$. -/
abbrev ltMinusLang : Language.{0, 0} := ⟨fun _ ↦ Empty, LTMinusRel⟩

/-- The full structure language $L_{\mathbb{T}}$ on $\mathbb{T}$. -/
abbrev ltLang : Language.{0, 0} := ⟨LTFunc, LTMinusRel⟩

instance instStructureLTMinusTSet : ltMinusLang.Structure ↥TSet where
  funMap {_} f := isEmptyElim f
  RelMap {n} r xs := match n, r with
    | 3, .pair => (xs 2).1 = bPair (xs 0).1 (xs 1).1
    | 2, .aRel k => (xs 1).1 = aMap (k + 2) (xs 0).1
    | 2, .rRel m => (xs 1).1 = rMap m (xs 0).1

noncomputable instance instStructureLTTSet : ltLang.Structure ↥TSet where
  funMap {n} f xs := match n, f with
    | 1, .succ => tSucc (xs 0)
  RelMap {n} r xs := match n, r with
    | 3, .pair => (xs 2).1 = bPair (xs 0).1 (xs 1).1
    | 2, .aRel k => (xs 1).1 = aMap (k + 2) (xs 0).1
    | 2, .rRel m => (xs 1).1 = rMap m (xs 0).1

/-- Semantic $L_{\mathbb{T}}^-$-homomorphism condition on a subset `X ⊆ ↥TSet`. -/
def IsLTMinusHomOn (X : Set ↥TSet) (F : ↥TSet → ↥TSet) : Prop :=
  (∀ u v w : ↥TSet, u ∈ X → v ∈ X → w ∈ X →
    w.1 = bPair u.1 v.1 → (F w).1 = bPair (F u).1 (F v).1) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet, u ∈ X → w ∈ X →
    w.1 = aMap n u.1 → (F w).1 = aMap n (F u).1) ∧
  (∀ (m : ℤ) (u w : ↥TSet), u ∈ X → w ∈ X →
    w.1 = rMap m u.1 → (F w).1 = rMap m (F u).1)

theorem isLTMinusHomOn_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet} :
    IsLTMinusHomOn X F ↔
      (∀ u v w : ↥TSet, u ∈ X → v ∈ X → w ∈ X →
        w.1 = bPair u.1 v.1 → (F w).1 = bPair (F u).1 (F v).1) ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet, u ∈ X → w ∈ X →
        w.1 = aMap n u.1 → (F w).1 = aMap n (F u).1) ∧
      (∀ (m : ℤ) (u w : ↥TSet), u ∈ X → w ∈ X →
        w.1 = rMap m u.1 → (F w).1 = rMap m (F u).1) := by rfl

theorem IsLTMinusHomOn.bPair {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsLTMinusHomOn X F)
    {u v w : ↥TSet} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) (heq : w.1 = bPair u.1 v.1) :
    (F w).1 = bPair (F u).1 (F v).1 := hF.1 u v w hu hv hw heq

theorem IsLTMinusHomOn.aMap {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsLTMinusHomOn X F)
    {n : ℕ} (hn : 2 ≤ n) {u w : ↥TSet} (hu : u ∈ X) (hw : w ∈ X) (heq : w.1 = aMap n u.1) :
    (F w).1 = aMap n (F u).1 := hF.2.1 n hn u w hu hw heq

theorem IsLTMinusHomOn.rMap {X : Set ↥TSet} {F : ↥TSet → ↥TSet} (hF : IsLTMinusHomOn X F)
    (m : ℤ) {u w : ↥TSet} (hu : u ∈ X) (hw : w ∈ X) (heq : w.1 = rMap m u.1) :
    (F w).1 = rMap m (F u).1 := hF.2.2 m u w hu hw heq

/-- Semantic $L_{\mathbb{T}}^-$-embedding condition on a subset `X ⊆ ↥TSet`. -/
def IsLTMinusEmbeddingOn (X : Set ↥TSet) (F : ↥TSet → ↥TSet) : Prop :=
  Set.InjOn F X ∧
  (∀ u v w : ↥TSet, u ∈ X → v ∈ X → w ∈ X →
    (w.1 = bPair u.1 v.1 ↔ (F w).1 = bPair (F u).1 (F v).1)) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet, u ∈ X → w ∈ X →
    (w.1 = aMap n u.1 ↔ (F w).1 = aMap n (F u).1)) ∧
  (∀ (m : ℤ) (u w : ↥TSet), u ∈ X → w ∈ X →
    (w.1 = rMap m u.1 ↔ (F w).1 = rMap m (F u).1))

theorem isLTMinusEmbeddingOn_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet} :
    IsLTMinusEmbeddingOn X F ↔
      Set.InjOn F X ∧
      (∀ u v w : ↥TSet, u ∈ X → v ∈ X → w ∈ X →
        (w.1 = bPair u.1 v.1 ↔ (F w).1 = bPair (F u).1 (F v).1)) ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet, u ∈ X → w ∈ X →
        (w.1 = aMap n u.1 ↔ (F w).1 = aMap n (F u).1)) ∧
      (∀ (m : ℤ) (u w : ↥TSet), u ∈ X → w ∈ X →
        (w.1 = rMap m u.1 ↔ (F w).1 = rMap m (F u).1)) := by rfl

theorem IsLTMinusEmbeddingOn.injOn {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTMinusEmbeddingOn X F) : Set.InjOn F X := hF.1

theorem IsLTMinusEmbeddingOn.bPair_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTMinusEmbeddingOn X F) {u v w : ↥TSet} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) :
    w.1 = bPair u.1 v.1 ↔ (F w).1 = bPair (F u).1 (F v).1 := hF.2.1 u v w hu hv hw

theorem IsLTMinusEmbeddingOn.aMap_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTMinusEmbeddingOn X F) {n : ℕ} (hn : 2 ≤ n) {u w : ↥TSet}
    (hu : u ∈ X) (hw : w ∈ X) :
    w.1 = aMap n u.1 ↔ (F w).1 = aMap n (F u).1 := hF.2.2.1 n hn u w hu hw

theorem IsLTMinusEmbeddingOn.rMap_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTMinusEmbeddingOn X F) (m : ℤ) {u w : ↥TSet} (hu : u ∈ X) (hw : w ∈ X) :
    w.1 = rMap m u.1 ↔ (F w).1 = rMap m (F u).1 := hF.2.2.2 m u w hu hw

/-- Semantic $L_{\mathbb{T}}$-homomorphism condition on a subset `X ⊆ ↥TSet`. -/
def IsLTHomOn (X : Set ↥TSet) (F : ↥TSet → ↥TSet) : Prop :=
  (∀ w ∈ X, F (tSucc w) = tSucc (F w)) ∧ IsLTMinusHomOn X F

theorem isLTHomOn_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet} :
    IsLTHomOn X F ↔ (∀ w ∈ X, F (tSucc w) = tSucc (F w)) ∧ IsLTMinusHomOn X F := by rfl

/-- Semantic $L_{\mathbb{T}}$-embedding condition on a subset `X ⊆ ↥TSet`. -/
def IsLTEmbeddingOn (X : Set ↥TSet) (F : ↥TSet → ↥TSet) : Prop :=
  (∀ w ∈ X, F (tSucc w) = tSucc (F w)) ∧ IsLTMinusEmbeddingOn X F

theorem isLTEmbeddingOn_iff {X : Set ↥TSet} {F : ↥TSet → ↥TSet} :
    IsLTEmbeddingOn X F ↔
      (∀ w ∈ X, F (tSucc w) = tSucc (F w)) ∧ IsLTMinusEmbeddingOn X F := by rfl

theorem IsLTEmbeddingOn.tSucc_eq {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTEmbeddingOn X F) {w : ↥TSet} (hw : w ∈ X) : F (tSucc w) = tSucc (F w) := hF.1 w hw

/-- An $L_{\mathbb{T}}$-isomorphism between subsets `X, Y ⊆ ↥TSet`. -/
def IsLTIsoOn (X Y : Set ↥TSet) (F : ↥TSet → ↥TSet) : Prop :=
  IsLTEmbeddingOn X F ∧ F '' X = Y

theorem isLTIsoOn_iff {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet} :
    IsLTIsoOn X Y F ↔ IsLTEmbeddingOn X F ∧ F '' X = Y := by rfl

theorem IsLTIsoOn.isLTEmbeddingOn {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTIsoOn X Y F) : IsLTEmbeddingOn X F := hF.1

theorem IsLTIsoOn.image_eq {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTIsoOn X Y F) : F '' X = Y := hF.2

theorem IsLTMinusHomOn.mono {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hsub : Y ⊆ X) (hF : IsLTMinusHomOn X F) : IsLTMinusHomOn Y F :=
  ⟨fun u v w hu hv hw ↦ hF.1 u v w (hsub hu) (hsub hv) (hsub hw),
   fun n hn u w hu hw ↦ hF.2.1 n hn u w (hsub hu) (hsub hw),
   fun m u w hu hw ↦ hF.2.2 m u w (hsub hu) (hsub hw)⟩

theorem IsLTMinusEmbeddingOn.isLTMinusHomOn {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTMinusEmbeddingOn X F) : IsLTMinusHomOn X F :=
  ⟨fun u v w hu hv hw h ↦ (hF.2.1 u v w hu hv hw).mp h,
   fun n hn u w hu hw h ↦ (hF.2.2.1 n hn u w hu hw).mp h,
   fun m u w hu hw h ↦ (hF.2.2.2 m u w hu hw).mp h⟩

theorem IsLTMinusEmbeddingOn.mono {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hsub : Y ⊆ X) (hF : IsLTMinusEmbeddingOn X F) : IsLTMinusEmbeddingOn Y F :=
  ⟨hF.1.mono hsub,
   fun u v w hu hv hw ↦ hF.2.1 u v w (hsub hu) (hsub hv) (hsub hw),
   fun n hn u w hu hw ↦ hF.2.2.1 n hn u w (hsub hu) (hsub hw),
   fun m u w hu hw ↦ hF.2.2.2 m u w (hsub hu) (hsub hw)⟩

theorem IsLTEmbeddingOn.isLTMinusEmbeddingOn {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTEmbeddingOn X F) : IsLTMinusEmbeddingOn X F := hF.2

theorem IsLTEmbeddingOn.isLTHomOn {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hF : IsLTEmbeddingOn X F) : IsLTHomOn X F :=
  ⟨hF.1, hF.2.isLTMinusHomOn⟩

theorem IsLTEmbeddingOn.mono {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hsub : Y ⊆ X) (hF : IsLTEmbeddingOn X F) : IsLTEmbeddingOn Y F :=
  ⟨fun w hw ↦ hF.1 w (hsub hw), hF.2.mono hsub⟩

theorem IsLTHomOn.tSucc_iterate_of_closed {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hclosed : ∀ w ∈ X, tSucc w ∈ X) (hsucc : ∀ w ∈ X, F (tSucc w) = tSucc (F w))
    (k : ℕ) {w : ↥TSet} (hw : w ∈ X) :
    tSucc^[k] w ∈ X ∧ F (tSucc^[k] w) = tSucc^[k] (F w) := by
  induction k with
  | zero => exact ⟨hw, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hclosed _ ih.1, by rw [hsucc _ ih.1, ih.2]⟩

theorem IsLTHomOn.tPred_of_closed {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hpred : ∀ w ∈ X, tPred w ∈ X) (hsucc : ∀ w ∈ X, F (tSucc w) = tSucc (F w))
    {w : ↥TSet} (hw : w ∈ X) : F (tPred w) = tPred (F w) := by
  have heq := hsucc (tPred w) (hpred w hw)
  rw [tSucc_tPred] at heq
  exact tSucc_injective (by simpa [tSucc_tPred] using heq.symm)

theorem IsLTHomOn.tSuccZ_of_closed {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hsuccX : ∀ w ∈ X, tSucc w ∈ X) (hpredX : ∀ w ∈ X, tPred w ∈ X)
    (hsuccF : ∀ w ∈ X, F (tSucc w) = tSucc (F w)) (r : ℤ) {w : ↥TSet} (hw : w ∈ X) :
    tSuccZ r w ∈ X ∧ F (tSuccZ r w) = tSuccZ r (F w) := by
  induction r using Int.induction_on with
  | zero => simp [hw]
  | succ k ih =>
    rw [tSuccZ_add_one, tSuccZ_add_one]
    exact ⟨hsuccX _ ih.1, by rw [hsuccF _ ih.1, ih.2]⟩
  | pred k ih =>
    rw [tSuccZ_sub_one, tSuccZ_sub_one]
    exact ⟨hpredX _ ih.1,
      by rw [IsLTHomOn.tPred_of_closed hpredX hsuccF ih.1, ih.2]⟩

theorem IsLTIsoOn.id (X : Set ↥TSet) : IsLTIsoOn X X id :=
  ⟨⟨fun _ _ ↦ rfl, Set.injOn_id X, fun _ _ _ _ _ _ ↦ Iff.rfl,
    fun _ _ _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩, Set.image_id X⟩

theorem IsLTIsoOn.symm {X Y : Set ↥TSet} {F G : ↥TSet → ↥TSet}
    (hclosed : ∀ w ∈ X, tSucc w ∈ X) (hF : IsLTIsoOn X Y F)
    (hG_mem : ∀ y ∈ Y, G y ∈ X) (hFG : ∀ y ∈ Y, F (G y) = y) (hGF : ∀ x ∈ X, G (F x) = x) :
    IsLTIsoOn Y X G := by
  refine ⟨⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_,
      fun u v w hu hv hw ↦ ?_, fun n hn u w hu hw ↦ ?_, fun m u w hu hw ↦ ?_⟩, ?_⟩
  · have hGx := hG_mem y hy
    have hsuccX := hclosed (G y) hGx
    have hFsucc : F (tSucc (G y)) = tSucc y := by rw [hF.1.1 _ hGx, hFG y hy]
    calc
      G (tSucc y) = G (F (tSucc (G y))) := by rw [hFsucc]
      _ = tSucc (G y) := hGF _ hsuccX
  · calc
      y₁ = F (G y₁) := (hFG y₁ hy₁).symm
      _ = F (G y₂) := by rw [heq]
      _ = y₂ := hFG y₂ hy₂
  · have he := hF.1.2.2.1 (G u) (G v) (G w) (hG_mem u hu) (hG_mem v hv) (hG_mem w hw)
    rw [hFG u hu, hFG v hv, hFG w hw] at he
    exact he.symm
  · have he := hF.1.2.2.2.1 n hn (G u) (G w) (hG_mem u hu) (hG_mem w hw)
    rw [hFG u hu, hFG w hw] at he
    exact he.symm
  · have he := hF.1.2.2.2.2 m (G u) (G w) (hG_mem u hu) (hG_mem w hw)
    rw [hFG u hu, hFG w hw] at he
    exact he.symm
  · ext x
    refine ⟨?_, fun hx ↦ ⟨F x, hF.2 ▸ ⟨x, hx, rfl⟩, hGF x hx⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hG_mem y hy

/-! ### Partial embedding into `MModel` (`cantor_robinson.tex`, lines 1737–1857) -/

/-- Partial `robinsonLang`-embedding condition on `S ⊆ MModel`. -/
def IsPartialRobEmbeddingOn (S : Set MModel) (G : MModel → MModel) : Prop :=
  Set.InjOn G S ∧
  (qZero MModel ∈ S → G (qZero MModel) = qZero MModel) ∧
  (∀ x ∈ S, G (qSucc MModel x) = qSucc MModel (G x)) ∧
  (∀ u v w : MModel, u ∈ S → v ∈ S → w ∈ S →
    (w = qAdd MModel u v ↔ G w = qAdd MModel (G u) (G v))) ∧
  (∀ u v w : MModel, u ∈ S → v ∈ S → w ∈ S →
    (w = qMul MModel u v ↔ G w = qMul MModel (G u) (G v)))

theorem isPartialRobEmbeddingOn_iff {S : Set MModel} {G : MModel → MModel} :
    IsPartialRobEmbeddingOn S G ↔
      Set.InjOn G S ∧
      (qZero MModel ∈ S → G (qZero MModel) = qZero MModel) ∧
      (∀ x ∈ S, G (qSucc MModel x) = qSucc MModel (G x)) ∧
      (∀ u v w : MModel, u ∈ S → v ∈ S → w ∈ S →
        (w = qAdd MModel u v ↔ G w = qAdd MModel (G u) (G v))) ∧
      (∀ u v w : MModel, u ∈ S → v ∈ S → w ∈ S →
        (w = qMul MModel u v ↔ G w = qMul MModel (G u) (G v))) := by rfl

/-- Extension of a map `F : ↥TSet → ↥TSet` to `MModel` fixing `ℕ`. -/
def extendToMModel (F : ↥TSet → ↥TSet) : MModel → MModel :=
  Sum.elim Sum.inl (fun g ↦ Sum.inr (F g))

@[simp]
theorem extendToMModel_inl (F : ↥TSet → ↥TSet) (n : ℕ) :
    extendToMModel F (Sum.inl n) = Sum.inl n := by rw [extendToMModel]; rfl

@[simp]
theorem extendToMModel_inr (F : ↥TSet → ↥TSet) (g : ↥TSet) :
    extendToMModel F (Sum.inr g) = Sum.inr (F g) := by rw [extendToMModel]; rfl

private theorem mem_stdPart_or_inr {X : Set ↥TSet} {g : ↥TSet}
    (hg : (Sum.inr g : MModel) ∈ stdPart MModel ∪ Sum.inr '' X) : g ∈ X := by
  rcases hg with hstd | ⟨g', hg', h_eq⟩
  · exact absurd hstd (sum_inr_notMem_stdPart_mModel g)
  · cases h_eq; exact hg'

/-- Lemma (`cantor_robinson.tex`, lines 1737–1857): if `X ⊆ ↥TSet` is closed under
$\mathrm{S}^{\mathcal{M}}$ and `F : X → ↥TSet` is a `Good` $L_{\mathbb{T}}$-embedding, then
the extension of `F` by the identity on $\mathbb{N}$ is a partial embedding of $X \cup \mathbb{N}$
into $\mathcal{M}$. -/
theorem partialEmbedding_of_good_ltEmbedding {X : Set ↥TSet} (hclosed : ∀ w ∈ X, tSucc w ∈ X)
    {F : ↥TSet → ↥TSet} (hgood : IsGoodOn X F) (hF : IsLTEmbeddingOn X F) :
    IsPartialRobEmbeddingOn (stdPart MModel ∪ Sum.inr '' X) (extendToMModel F) := by
  have hinj : Set.InjOn (extendToMModel F) (stdPart MModel ∪ Sum.inr '' X) := by
    rintro (m | u) hu (n | v) hv heq
    · simpa using heq
    · simp at heq
    · simp at heq
    · simp only [extendToMModel_inr, Sum.inr.injEq] at heq
      exact congrArg Sum.inr (hF.2.1 (mem_stdPart_or_inr hu) (mem_stdPart_or_inr hv) heq)
  refine ⟨hinj, fun _ ↦ by simp, fun x hx ↦ ?_, fun u v w hu hv hw ↦ ?_,
      fun u v w hu hv hw ↦ ?_⟩
  · rcases x with n | g
    · simp
    · simp only [qSucc_mModel, mSucc_inr, extendToMModel_inr, Sum.inr.injEq]
      exact hF.1 g (mem_stdPart_or_inr hx)
  · rcases w with m | w'
    · rcases u with n₁ | u' <;> rcases v with n₂ | v' <;> simp
    · have hw' := mem_stdPart_or_inr hw
      rcases u with n₁ | u' <;> rcases v with n₂ | v'
      · simp
      · have hv' := mem_stdPart_or_inr hv
        have hit := IsLTHomOn.tSucc_iterate_of_closed hclosed hF.1 n₁ hv'
        simp only [qAdd_mModel, mAdd_inl_inr, extendToMModel_inl, extendToMModel_inr,
          Sum.inr.injEq]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [h, hit.2]
        · rw [← hit.2] at h; exact hF.2.1 hw' hit.1 h
      · have hu' := mem_stdPart_or_inr hu
        have hit := IsLTHomOn.tSucc_iterate_of_closed hclosed hF.1 n₂ hu'
        simp only [qAdd_mModel, mAdd_inr_inl, extendToMModel_inr, extendToMModel_inl,
          Sum.inr.injEq]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [h, hit.2]
        · rw [← hit.2] at h; exact hF.2.1 hw' hit.1 h
      · have hu' := mem_stdPart_or_inr hu
        have hv' := mem_stdPart_or_inr hv
        simp only [qAdd_mModel, mAdd_inr_inr, extendToMModel_inr, Sum.inr.injEq, Subtype.ext_iff]
        exact hF.2.2.1 u' v' w' hu' hv' hw'
  · rcases w with m | w'
    · rcases u with n₁ | u' <;> rcases v with (_ | n₂) | v' <;> simp
    · have hw' := mem_stdPart_or_inr hw
      rcases u with n₁ | u' <;> rcases v with (_ | n₂) | v'
      · simp
      · simp
      · have hv' := mem_stdPart_or_inr hv
        simp only [qMul_mModel, mMul_inl_inr, extendToMModel_inl, extendToMModel_inr,
          Sum.inr.injEq, Subtype.ext_iff, hgood.2 v' hv']
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have heq := hgood.fixes_dZero hw' ⟨n₁ * tChi v', h⟩
          rw [heq]; exact h
        · have heq := hgood.eq_of_isDZero_image hw' ⟨n₁ * tChi v', h⟩
          rw [← heq]; exact h
      · simp
      · have hu' := mem_stdPart_or_inr hu
        rcases n₂ with _ | n₂
        · simp only [qMul_mModel, mMul_inr_succ, Nat.zero_add, aMap_one, extendToMModel_inr,
            extendToMModel_inl, Sum.inr.injEq, Subtype.ext_iff]
          rw [← Subtype.ext_iff, ← Subtype.ext_iff]
          exact (hF.2.1.eq_iff hw' hu').symm
        · simp only [qMul_mModel, mMul_inr_succ, extendToMModel_inr, extendToMModel_inl,
            Sum.inr.injEq, Subtype.ext_iff]
          exact hF.2.2.2.1 (n₂ + 2) (by omega) u' w' hu' hw'
      · have hu' := mem_stdPart_or_inr hu
        have hv' := mem_stdPart_or_inr hv
        simp only [qMul_mModel, mMul_inr_inr, extendToMModel_inr, Sum.inr.injEq, Subtype.ext_iff,
          hgood.2 v' hv']
        exact hF.2.2.2.2 (tChi v') u' w' hu' hw'

end Papers.arxiv_2509_15191

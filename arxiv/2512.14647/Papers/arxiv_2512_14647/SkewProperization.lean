module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, Philip Sink, "A Semantics
   for Belief in Simplicial Complexes", arXiv:2512.14647 (v2), https://arxiv.org/abs/2512.14647,
   DOI: https://doi.org/10.4204/EPTCS.447.10. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14647.SimplicialTranslation
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Skew Properization of Relational Knowledge-Belief Models (`arXiv:2512.14647v2`)

Skew properization from Section 4 (`\label{sec:prop}`, lines 545–669: Propositions 4.1–4.4 /
Propositions 3–6 and Theorem 4.5 / Theorem 2 `\label{thm:note}`) and its extension to relational
knowledge-and-belief models in Sections 3 and 5 (Theorem 5.1 / Theorem 3 `\label{Thm:Comp}`,
lines 493, 715, 881–918) of Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in
Simplicial Complexes"* (`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), stated on `SetRel`
and `LowerSet` under standard Lean axioms: `skewRel`, `diagonalSlice`, `diagonalSliceEquiv`,
`finiteDiagonalSlice`, `finiteDiagonalSlice_partition_and_bijOn`, `RelationalFrame.skewFrame`,
`RelationalModel.skewModel`, `RelationalModel.skewModelEquiv`, `RelationalModel.finiteSkewModel`,
`RelationalBeliefFrame.skewBeliefFrame`, `RelationalBeliefModel.skewBeliefModel`,
`RelationalBeliefModel.skewBeliefModelEquiv`, `defaultWorldGroup`, `defaultWorldInj`, and
`properize`.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

open scoped SetRel

/-! ### Skewed Accessibility Relation -/

/-- The skewed relation $\tilde{R}_a$ on $W \times G$ over an additive group $G$ with
respect to $g : W \to G$ and distinguished agent $b \in Ag$. -/
def skewRel {Ag W G : Type*} [AddGroup G] (r : Ag → SetRel W W) (g : W → G) (b a : Ag) :
    SetRel (W × G) (W × G) := {p | (a = b → p.1.2 - g p.1.1 = p.2.2 - g p.2.1) ∧
  (a ≠ b → p.1.2 = p.2.2) ∧ p.1.1 ~[r a] p.2.1}
/-- Definitional expansion of `skewRel`. -/
theorem skewRel_def {Ag W G : Type*} [AddGroup G] (r : Ag → SetRel W W) (g : W → G) (b a : Ag) :
    skewRel r g b a = {p : (W × G) × (W × G) | (a = b → p.1.2 - g p.1.1 = p.2.2 - g p.2.1) ∧
      (a ≠ b → p.1.2 = p.2.2) ∧ p.1.1 ~[r a] p.2.1} := rfl
/-- Membership characterization for `skewRel`. -/
theorem mem_skewRel_iff {Ag W G : Type*} [AddGroup G] {r : Ag → SetRel W W} {g : W → G}
    {b a : Ag} {x y : W × G} : x ~[skewRel r g b a] y ↔
      (a = b → x.2 - g x.1 = y.2 - g y.1) ∧ (a ≠ b → x.2 = y.2) ∧ x.1 ~[r a] y.1 := Iff.rfl
/-- Characterization of `skewRel` for the distinguished agent $b$. -/
@[simp, grind =] theorem mem_skewRel_self_iff {Ag W G : Type*} [AddGroup G] {r : Ag → SetRel W W}
    {g : W → G} {b : Ag} {x y : W × G} : x ~[skewRel r g b b] y ↔
      x.2 - g x.1 = y.2 - g y.1 ∧ x.1 ~[r b] y.1 := by simp [mem_skewRel_iff]
/-- Characterization of `skewRel` for an agent $a \neq b$. -/
theorem mem_skewRel_of_ne_iff {Ag W G : Type*} [AddGroup G] {r : Ag → SetRel W W} {g : W → G}
    {b a : Ag} (hab : a ≠ b) {x y : W × G} :
    x ~[skewRel r g b a] y ↔ x.2 = y.2 ∧ x.1 ~[r a] y.1 := by simp [mem_skewRel_iff, hab]
/-- Forth property of `Prod.fst` for `skewRel`: if $x \tilde{R}_a y$, then $x.1 \sim[R_a] y.1$. -/
theorem skewRel_forth {Ag W G : Type*} [AddGroup G] {r : Ag → SetRel W W} {g : W → G}
    {b a : Ag} {x y : W × G} (h : x ~[skewRel r g b a] y) : x.1 ~[r a] y.1 := h.2.2
/-- Back property of `Prod.fst` for `skewRel`: lifting $x.1 \sim[R_a] w'$ to $W \times G$. -/
theorem skewRel_back {Ag W G : Type*} [AddGroup G] (r : Ag → SetRel W W) (g : W → G)
    (b a : Ag) (x : W × G) {w' : W} (hr : x.1 ~[r a] w') :
    ∃ y : W × G, x ~[skewRel r g b a] y ∧ y.1 = w' := by
  by_cases hab : a = b
  · subst hab; exact ⟨(w', x.2 - g x.1 + g w'), mem_skewRel_self_iff.2 ⟨by simp, hr⟩, rfl⟩
  · exact ⟨(w', x.2), (mem_skewRel_of_ne_iff hab).2 ⟨rfl, hr⟩, rfl⟩
/-- `Prod.fst` is a `SetRel.IsFrameBoundedMorphism` from `skewRel r g b a` to `r a`. -/
theorem isFrameBoundedMorphism_fst_skewRel {Ag W G : Type*} [AddGroup G]
    (r : Ag → SetRel W W) (g : W → G) (b a : Ag) :
    (skewRel r g b a).IsFrameBoundedMorphism (r a) Prod.fst :=
  ⟨fun _ _ h ↦ skewRel_forth h, fun x _ hr ↦ skewRel_back r g b a x hr⟩

/-! ### Diagonal Slices (Section 4, Propositions 4.1 & 4.4) -/

/-- General group diagonal slice $\tilde{W}_\ell = \{p \in W \times W \mid g(p.2) - g(p.1) = \ell\}$
associated to an equivalence $g : W \simeq G$ into an additive group $G$
(`AIML26Submission6.25.26.tex`, Section 4, Proposition 4.4 / Proposition 6, lines 629–631). -/
def diagonalSlice {W G : Type*} [AddGroup G] (g : W ≃ G) (ℓ : G) : Set (W × W) :=
  {p : W × W | g p.2 - g p.1 = ℓ}

/-- Definitional expansion of `diagonalSlice`. -/
theorem diagonalSlice_def {W G : Type*} [AddGroup G] (g : W ≃ G) (ℓ : G) :
    diagonalSlice g ℓ = {p : W × W | g p.2 - g p.1 = ℓ} := rfl

/-- Membership characterization for `diagonalSlice`. -/
@[simp, grind =] theorem mem_diagonalSlice_iff {W G : Type*} [AddGroup G] (g : W ≃ G) (ℓ : G)
    {p : W × W} : p ∈ diagonalSlice g ℓ ↔ g p.2 - g p.1 = ℓ := Iff.rfl

/-- The diagonal slices `diagonalSlice g ℓ` for $\ell \in G$ are pairwise disjoint. -/
theorem pairwiseDisjoint_diagonalSlice {W G : Type*} [AddGroup G] (g : W ≃ G) :
    Set.PairwiseDisjoint (Set.univ : Set G) (diagonalSlice g) := by
  intro ℓ₁ _ ℓ₂ _ hne
  change Disjoint (diagonalSlice g ℓ₁) (diagonalSlice g ℓ₂)
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

/-- The union of all diagonal slices `diagonalSlice g ℓ` over $\ell \in G$ is `Set.univ`. -/
theorem iUnion_diagonalSlice {W G : Type*} [AddGroup G] (g : W ≃ G) :
    (⋃ ℓ : G, diagonalSlice g ℓ) = Set.univ := by
  ext p
  simp

/-- Every pair $p \in W \times W$ belongs to a unique diagonal slice `diagonalSlice g ℓ`. -/
theorem existsUnique_mem_diagonalSlice {W G : Type*} [AddGroup G] (g : W ≃ G) (p : W × W) :
    ∃! ℓ : G, p ∈ diagonalSlice g ℓ :=
  ⟨g p.2 - g p.1, rfl, fun _ hℓ ↦ hℓ.symm⟩

/-- First-coordinate projection `Prod.fst` is a bijection from `diagonalSlice g ℓ` onto
`Set.univ` (`AIML26Submission6.25.26.tex`, Section 4, lines 629–631). -/
theorem bijOn_fst_diagonalSlice {W G : Type*} [AddGroup G] (g : W ≃ G) (ℓ : G) :
    Set.BijOn Prod.fst (diagonalSlice g ℓ) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ hfst
    apply Prod.ext hfst
    apply g.injective
    rw [mem_diagonalSlice_iff] at hp₁ hp₂
    calc
      g p₁.2 = (g p₁.2 - g p₁.1) + g p₁.1 := (sub_add_cancel _ _).symm
      _ = ℓ + g p₁.1 := by rw [hp₁]
      _ = ℓ + g p₂.1 := by rw [hfst]
      _ = (g p₂.2 - g p₂.1) + g p₂.1 := by rw [hp₂]
      _ = g p₂.2 := sub_add_cancel _ _
  · intro w _
    refine ⟨(w, g.symm (ℓ + g w)), ?_, rfl⟩
    simp

/-- Explicit equivalence `diagonalSlice g ℓ ≃ W` induced by `Prod.fst`. -/
def diagonalSliceEquiv {W G : Type*} [AddGroup G] (g : W ≃ G) (ℓ : G) :
    diagonalSlice g ℓ ≃ W where
  toFun p := p.1.1
  invFun w := ⟨(w, g.symm (ℓ + g w)), by simp⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply g.injective
      have hp : g p.1.2 - g p.1.1 = ℓ := p.2
      simp [← hp]
  right_inv _ := rfl

/-- Forward application of `diagonalSliceEquiv` projects to the first coordinate. -/
@[simp, grind =] theorem diagonalSliceEquiv_apply {W G : Type*} [AddGroup G] (g : W ≃ G)
    (ℓ : G) (p : diagonalSlice g ℓ) : diagonalSliceEquiv g ℓ p = p.1.1 := rfl

/-- Inverse application of `diagonalSliceEquiv` sends `w` to `(w, g.symm (ℓ + g w))`. -/
@[simp, grind =] theorem diagonalSliceEquiv_symm_apply {W G : Type*} [AddGroup G] (g : W ≃ G)
    (ℓ : G) (w : W) : ((diagonalSliceEquiv g ℓ).symm w : W × W) = (w, g.symm (ℓ + g w)) := rfl

/-- Finite diagonal slice $\tilde{W}_\ell = \{(w_j, w_k) \in W \times W \mid k - j \equiv \ell
\pmod{m}\}$ associated to an enumeration `e : W ≃ Fin m` (`AIML26Submission6.25.26.tex`,
Section 4, lines 563–565). -/
def finiteDiagonalSlice {W : Type*} {m : ℕ} (e : W ≃ Fin m) (ℓ : Fin m) : Set (W × W) :=
  {p : W × W | ((e p.2 : ℤ) - (e p.1 : ℤ)) ≡ (ℓ : ℤ) [ZMOD m]}

/-- Definitional expansion of `finiteDiagonalSlice`. -/
theorem finiteDiagonalSlice_def {W : Type*} {m : ℕ} (e : W ≃ Fin m) (ℓ : Fin m) :
    finiteDiagonalSlice e ℓ = {p : W × W | ((e p.2 : ℤ) - (e p.1 : ℤ)) ≡ (ℓ : ℤ) [ZMOD m]} := rfl

/-- Membership characterization for `finiteDiagonalSlice`. -/
@[simp, grind =] theorem mem_finiteDiagonalSlice_iff {W : Type*} {m : ℕ} (e : W ≃ Fin m)
    (ℓ : Fin m) {p : W × W} :
    p ∈ finiteDiagonalSlice e ℓ ↔ ((e p.2 : ℤ) - (e p.1 : ℤ)) ≡ (ℓ : ℤ) [ZMOD m] := Iff.rfl

private theorem mem_finiteDiagonalSlice_succ_iff {W : Type*} {n : ℕ} (e : W ≃ Fin (n + 1))
    (ℓ : Fin (n + 1)) (p : W × W) :
    p ∈ finiteDiagonalSlice e ℓ ↔
      p ∈ diagonalSlice (e.trans (ZMod.finEquiv (n + 1)).toEquiv) (ZMod.finEquiv (n + 1) ℓ) := by
  have hcast : ∀ x : Fin (n + 1), ((x : ℤ) : ZMod (n + 1)) = ZMod.finEquiv (n + 1) x :=
    fun x ↦ ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) x)
  rw [mem_finiteDiagonalSlice_iff, mem_diagonalSlice_iff, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [hcast (e p.2), hcast (e p.1), hcast ℓ]

/-- The finite diagonal slices `finiteDiagonalSlice e ℓ` for $\ell \in \mathrm{Fin}\, m$ are
pairwise disjoint. -/
theorem pairwiseDisjoint_finiteDiagonalSlice {W : Type*} {m : ℕ} (e : W ≃ Fin m) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (finiteDiagonalSlice e) := by
  rcases m with _ | n
  · intro ℓ₁
    exact Fin.elim0 ℓ₁
  · intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint (finiteDiagonalSlice e ℓ₁) (finiteDiagonalSlice e ℓ₂)
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hdisj := pairwiseDisjoint_diagonalSlice (e.trans (ZMod.finEquiv (n + 1)).toEquiv)
      (Set.mem_univ _) (Set.mem_univ _) ((ZMod.finEquiv (n + 1)).injective.ne hne)
    exact (Set.disjoint_left.1 hdisj) ((mem_finiteDiagonalSlice_succ_iff e ℓ₁ p).1 hp₁)
      ((mem_finiteDiagonalSlice_succ_iff e ℓ₂ p).1 hp₂)

/-- The union of all finite diagonal slices `finiteDiagonalSlice e ℓ` is `Set.univ`. -/
theorem iUnion_finiteDiagonalSlice {W : Type*} {m : ℕ} (e : W ≃ Fin m) :
    (⋃ ℓ : Fin m, finiteDiagonalSlice e ℓ) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases m with _ | n
  · exact Fin.elim0 (e p.1)
  · let g := e.trans (ZMod.finEquiv (n + 1)).toEquiv
    have hp : p ∈ ⋃ z : ZMod (n + 1), diagonalSlice g z := (iUnion_diagonalSlice g).symm ▸ trivial
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hp
    exact ⟨(ZMod.finEquiv (n + 1)).symm z,
      (mem_finiteDiagonalSlice_succ_iff e _ p).2 (by simpa [g] using hz)⟩

/-- Every pair $p \in W \times W$ belongs to a unique `finiteDiagonalSlice e ℓ`. -/
theorem existsUnique_mem_finiteDiagonalSlice {W : Type*} {m : ℕ} (e : W ≃ Fin m) (p : W × W) :
    ∃! ℓ : Fin m, p ∈ finiteDiagonalSlice e ℓ := by
  have hp : p ∈ ⋃ ℓ : Fin m, finiteDiagonalSlice e ℓ :=
    (iUnion_finiteDiagonalSlice e).symm ▸ Set.mem_univ p
  obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.1 hp
  refine ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ ?_⟩
  by_contra hne
  exact (Set.disjoint_left.1
    (pairwiseDisjoint_finiteDiagonalSlice e (Set.mem_univ _) (Set.mem_univ _) hne)) hℓ' hℓ

/-- First-coordinate projection `Prod.fst` maps each `finiteDiagonalSlice e ℓ` bijectively onto
`Set.univ`. -/
theorem bijOn_fst_finiteDiagonalSlice {W : Type*} {m : ℕ} (e : W ≃ Fin m) (ℓ : Fin m) :
    Set.BijOn Prod.fst (finiteDiagonalSlice e ℓ) Set.univ := by
  rcases m with _ | n
  · exact Fin.elim0 ℓ
  · have hEq : finiteDiagonalSlice e ℓ =
        diagonalSlice (e.trans (ZMod.finEquiv (n + 1)).toEquiv) (ZMod.finEquiv (n + 1) ℓ) := by
      ext p
      exact mem_finiteDiagonalSlice_succ_iff e ℓ p
    rw [hEq]
    exact bijOn_fst_diagonalSlice (e.trans (ZMod.finEquiv (n + 1)).toEquiv)
      (ZMod.finEquiv (n + 1) ℓ)

/-- Proposition 4.1 (Proposition 3, Section 4, lines 567–569 of `AIML26Submission6.25.26.tex`):
the finite diagonal slices $\{\tilde{W}_\ell : 0 \le \ell \le m - 1\}$ partition $W \times W$, and
for each $\ell$, projection to the first coordinate is a bijection between $\tilde{W}_\ell$ and
$W$. -/
theorem finiteDiagonalSlice_partition_and_bijOn {W : Type*} {m : ℕ} (e : W ≃ Fin m) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (finiteDiagonalSlice e) ∧
      (⋃ ℓ : Fin m, finiteDiagonalSlice e ℓ) = Set.univ ∧
      ∀ ℓ : Fin m, Set.BijOn Prod.fst (finiteDiagonalSlice e ℓ) Set.univ :=
  ⟨pairwiseDisjoint_finiteDiagonalSlice e, iUnion_finiteDiagonalSlice e,
    bijOn_fst_finiteDiagonalSlice e⟩

/-! ### Skew Frames and Models (Section 4, Proposition 4.4 & Theorem 4.5) -/

namespace RelationalFrame

variable {Ag W : Type*}

/-- The skew relational frame $\tilde{\mathcal{F}}$ on $W \times G$ for `F`, `g`, and `b`. -/
def skewFrame (F : RelationalFrame Ag W) (G : Type*) [AddGroup G] (g : W → G) (b : Ag) :
    RelationalFrame Ag (W × G) :=
  ⟨let ⟨w⟩ := F.nonempty_world; ⟨(w, 0)⟩, skewRel F.rel g b⟩
/-- The accessibility relation of `F.skewFrame G g b` is `skewRel F.rel g b`. -/
@[simp, grind =] theorem skewFrame_rel (F : RelationalFrame Ag W) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : (F.skewFrame G g b).rel = skewRel F.rel g b := rfl
/-- If `g : W → G` is injective and $\exists a \neq b$, then `F.skewFrame G g b` is proper. -/
theorem isProper_skewFrame (F : RelationalFrame Ag W) {G : Type*} [AddGroup G]
    {g : W → G} {b : Ag} (hg : Function.Injective g) (hAg : ∃ a : Ag, a ≠ b) :
    (F.skewFrame G g b).IsProper := by
  rw [isProper_iff]; rintro ⟨w, u⟩ ⟨w', u'⟩ hAll; obtain ⟨a, hab⟩ := hAg
  have hu : u = u' := ((mem_skewRel_of_ne_iff hab).1 (hAll a)).1
  have hSkew : u - g w = u' - g w' := (mem_skewRel_self_iff.1 (hAll b)).1
  rw [hu, sub_right_inj] at hSkew; exact Prod.ext (hg hSkew) hu
/-- `skewFrame` preserves transitivity. -/
theorem isTrans_skewFrame {F : RelationalFrame Ag W} (hF : F.IsTrans)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (F.skewFrame G g b).IsTrans :=
  fun a ↦ ⟨fun _ _ _ hxy hyz ↦ ⟨fun hab ↦ (hxy.1 hab).trans (hyz.1 hab),
    fun hab ↦ (hxy.2.1 hab).trans (hyz.2.1 hab), (hF a).trans _ _ _ hxy.2.2 hyz.2.2⟩⟩
/-- `skewFrame` preserves the Euclidean property. -/
theorem isEuclidean_skewFrame {F : RelationalFrame Ag W} (hF : F.IsEuclidean)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (F.skewFrame G g b).IsEuclidean :=
  fun a _ _ _ hxy hxz ↦ ⟨fun hab ↦ (hxy.1 hab).symm.trans (hxz.1 hab),
    fun hab ↦ (hxy.2.1 hab).symm.trans (hxz.2.1 hab), hF a hxy.2.2 hxz.2.2⟩
/-- `skewFrame` preserves seriality. -/
theorem isSerial_skewFrame {F : RelationalFrame Ag W} (hF : F.IsSerial)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (F.skewFrame G g b).IsSerial := fun a x ↦
  let ⟨_, hw'⟩ := hF a x.1; let ⟨y, hy, _⟩ := skewRel_back F.rel g b a x hw'; ⟨y, hy⟩
/-- `skewFrame` preserves reflexivity. -/
theorem isRefl_skewFrame {F : RelationalFrame Ag W} (hF : F.IsRefl)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (F.skewFrame G g b).IsRefl :=
  fun a ↦ ⟨fun x ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, (hF a).refl x.1⟩⟩
/-- `skewFrame` preserves symmetry. -/
theorem isSymm_skewFrame {F : RelationalFrame Ag W} (hF : F.IsSymm)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (F.skewFrame G g b).IsSymm :=
  fun a ↦ ⟨fun _ _ hxy ↦ ⟨fun hab ↦ (hxy.1 hab).symm, fun hab ↦ (hxy.2.1 hab).symm,
    (hF a).symm _ _ hxy.2.2⟩⟩
/-- `skewFrame` preserves introspectiveness (every relation being an equivalence relation). -/
theorem isIntrospective_skewFrame {F : RelationalFrame Ag W} (hF : F.IsIntrospective)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (F.skewFrame G g b).IsIntrospective :=
  (isIntrospective_iff_isRefl_isSymm_isTrans _).2 ⟨F.isRefl_skewFrame hF.isRefl G g b,
    F.isSymm_skewFrame hF.isSymm G g b, F.isTrans_skewFrame hF.isTrans G g b⟩

end RelationalFrame

namespace RelationalModel

variable {Ag P W : Type*}

/-- The skew relational model $\tilde{\mathcal{N}}$ on $W \times G$ for `N`, `g`, and `b`. -/
def skewModel (N : RelationalModel Ag P W) (G : Type*) [AddGroup G] (g : W → G) (b : Ag) :
    RelationalModel Ag P (W × G) where
  toRelationalFrame := N.toRelationalFrame.skewFrame G g b
  val p := {x : W × G | x.1 ∈ N.val p}
/-- The underlying frame of `N.skewModel G g b` is `N.toRelationalFrame.skewFrame G g b`. -/
@[simp, grind =] theorem skewModel_toRelationalFrame (N : RelationalModel Ag P W) (G : Type*)
    [AddGroup G] (g : W → G) (b : Ag) :
    (N.skewModel G g b).toRelationalFrame = N.toRelationalFrame.skewFrame G g b := rfl
/-- Definitional expansion of `(N.skewModel G g b).rel`. -/
theorem skewModel_rel_def (N : RelationalModel Ag P W) (G : Type*) [AddGroup G]
    (g : W → G) (b a : Ag) : (N.skewModel G g b).rel a = skewRel N.rel g b a := rfl
/-- The valuation of `N.skewModel G g b` pulls back `N.val` along `Prod.fst`. -/
@[simp, grind =] theorem skewModel_val (N : RelationalModel Ag P W) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) (p : P) :
    (N.skewModel G g b).val p = {x : W × G | x.1 ∈ N.val p} := rfl
/-- Projection to the first coordinate `Prod.fst : W × G → W` is surjective. -/
theorem surjective_fst_skewModel (G : Type*) [AddGroup G] :
    Function.Surjective (Prod.fst : W × G → W) := fun w ↦ ⟨(w, 0), rfl⟩
/-- Projection `Prod.fst : W × G → W` is a bounded morphism from `N.skewModel G g b` to `N`. -/
theorem isBoundedMorphism_fst_skewModel (N : RelationalModel Ag P W) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : IsBoundedMorphism (N.skewModel G g b) N Prod.fst :=
  ⟨fun _ _ ↦ Iff.rfl, fun a ↦ isFrameBoundedMorphism_fst_skewRel N.rel g b a⟩
/-- Satisfaction in `N.skewModel G g b` at `(w, u)` agrees with `N` at `w`. -/
@[simp, grind =] theorem satisfies_skewModel_iff (N : RelationalModel Ag P W) (G : Type*)
    [AddGroup G] (g : W → G) (b : Ag) (w : W) (u : G) (φ : EpistemicFormula Ag P) :
    (N.skewModel G g b).Satisfies (w, u) φ ↔ N.Satisfies w φ :=
  (N.isBoundedMorphism_fst_skewModel G g b).satisfies_iff (w, u) φ
/-- Validity in `N.skewModel G g b` is equivalent to validity in `N`. -/
theorem valid_skewModel_iff (N : RelationalModel Ag P W) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) (φ : EpistemicFormula Ag P) :
    (N.skewModel G g b).Valid φ ↔ N.Valid φ :=
  (N.isBoundedMorphism_fst_skewModel G g b).valid_iff_of_surjective (surjective_fst_skewModel G) φ
/-- If `g : W → G` is injective and $\exists a \neq b$, then `N.skewModel G g b` is proper. -/
theorem isProper_skewModel (N : RelationalModel Ag P W) {G : Type*} [AddGroup G]
    {g : W → G} {b : Ag} (hg : Function.Injective g) (hAg : ∃ a : Ag, a ≠ b) :
    (N.skewModel G g b).IsProper := N.toRelationalFrame.isProper_skewFrame hg hAg
/-- `skewModel` preserves transitivity. -/
theorem isTrans_skewModel {N : RelationalModel Ag P W} (hN : N.IsTrans) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : (N.skewModel G g b).IsTrans :=
  N.toRelationalFrame.isTrans_skewFrame hN G g b
/-- `skewModel` preserves the Euclidean property. -/
theorem isEuclidean_skewModel {N : RelationalModel Ag P W} (hN : N.IsEuclidean) (G : Type*)
    [AddGroup G] (g : W → G) (b : Ag) : (N.skewModel G g b).IsEuclidean :=
  N.toRelationalFrame.isEuclidean_skewFrame hN G g b
/-- `skewModel` preserves seriality. -/
theorem isSerial_skewModel {N : RelationalModel Ag P W} (hN : N.IsSerial) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : (N.skewModel G g b).IsSerial :=
  N.toRelationalFrame.isSerial_skewFrame hN G g b
/-- `skewModel` preserves reflexivity. -/
theorem isRefl_skewModel {N : RelationalModel Ag P W} (hN : N.IsRefl) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : (N.skewModel G g b).IsRefl :=
  N.toRelationalFrame.isRefl_skewFrame hN G g b
/-- `skewModel` preserves symmetry. -/
theorem isSymm_skewModel {N : RelationalModel Ag P W} (hN : N.IsSymm) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : (N.skewModel G g b).IsSymm :=
  N.toRelationalFrame.isSymm_skewFrame hN G g b
/-- `skewModel` preserves introspectiveness. -/
theorem isIntrospective_skewModel {N : RelationalModel Ag P W} (hN : N.IsIntrospective)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) : (N.skewModel G g b).IsIntrospective :=
  N.toRelationalFrame.isIntrospective_skewFrame hN G g b

/-- The $W \times W$ skew relational model for a bijection $g : W \simeq G$ and agent $b$. -/
def skewModelEquiv (N : RelationalModel Ag P W) {G : Type*} [AddGroup G]
    (g : W ≃ G) (b : Ag) : RelationalModel Ag P (W × W) where
  nonempty_world := let ⟨w⟩ := N.nonempty_world; ⟨(w, w)⟩
  rel a := {p | (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.2.1) ∧
    (a ≠ b → p.1.2 = p.2.2) ∧ p.1.1 ~[N.rel a] p.2.1}
  val p := {x : W × W | x.1 ∈ N.val p}
/-- Definitional expansion of `(N.skewModelEquiv g b).rel`. -/
theorem skewModelEquiv_rel_def (N : RelationalModel Ag P W) {G : Type*} [AddGroup G]
    (g : W ≃ G) (b a : Ag) : (N.skewModelEquiv g b).rel a = {p : (W × W) × (W × W) |
      (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.2.1) ∧ (a ≠ b → p.1.2 = p.2.2) ∧
      p.1.1 ~[N.rel a] p.2.1} := rfl
/-- Membership characterization for `(N.skewModelEquiv g b).rel`. -/
@[simp, grind =] theorem mem_skewModelEquiv_rel_iff (N : RelationalModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b a : Ag) {x y : W × W} :
    x ~[(N.skewModelEquiv g b).rel a] y ↔ (a = b → g x.2 - g x.1 = g y.2 - g y.1) ∧
      (a ≠ b → x.2 = y.2) ∧ x.1 ~[N.rel a] y.1 := Iff.rfl
/-- Valuation characterization for `N.skewModelEquiv g b`. -/
@[simp, grind =] theorem skewModelEquiv_val (N : RelationalModel Ag P W) {G : Type*} [AddGroup G]
    (g : W ≃ G) (b : Ag) (p : P) : (N.skewModelEquiv g b).val p = {x : W × W | x.1 ∈ N.val p} :=
  rfl
/-- For `skewModelEquiv`, projection `Prod.fst : W × W → W` is a bounded morphism onto `N`. -/
theorem isBoundedMorphism_fst_skewModelEquiv (N : RelationalModel Ag P W) {G : Type*} [AddGroup G]
    (g : W ≃ G) (b : Ag) : IsBoundedMorphism (N.skewModelEquiv g b) N Prod.fst :=
  ⟨fun _ _ ↦ Iff.rfl, fun a ↦ ⟨fun _ _ h ↦ h.2.2, fun x w' hw' ↦ by
    by_cases hab : a = b
    · subst hab; exact ⟨(w', g.symm (g x.2 - g x.1 + g w')),
        (N.mem_skewModelEquiv_rel_iff g a a).2 ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h, hw'⟩, rfl⟩
    · exact ⟨(w', x.2),
        (N.mem_skewModelEquiv_rel_iff g b a).2 ⟨fun h ↦ absurd h hab, fun _ ↦ rfl, hw'⟩, rfl⟩⟩⟩
/-- Satisfaction in `N.skewModelEquiv g b` at `(w, u)` agrees with `N` at `w`. -/
@[simp, grind =] theorem satisfies_skewModelEquiv_iff (N : RelationalModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b : Ag) (w u : W) (φ : EpistemicFormula Ag P) :
    (N.skewModelEquiv g b).Satisfies (w, u) φ ↔ N.Satisfies w φ :=
  (N.isBoundedMorphism_fst_skewModelEquiv g b).satisfies_iff (w, u) φ
/-- If there exists an agent $a \neq b$, then `N.skewModelEquiv g b` on $W \times W$ is proper. -/
theorem isProper_skewModelEquiv (N : RelationalModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) {b : Ag} (hAg : ∃ a : Ag, a ≠ b) :
    (N.skewModelEquiv g b).IsProper := by
  rw [RelationalFrame.isProper_iff]; rintro ⟨w, u⟩ ⟨w', u'⟩ hAll; obtain ⟨a, hab⟩ := hAg
  have hu : u = u' := ((N.mem_skewModelEquiv_rel_iff g b a).1 (hAll a)).2.1 hab
  have hSkew : g u - g w = g u' - g w' := ((N.mem_skewModelEquiv_rel_iff g b b).1 (hAll b)).1 rfl
  rw [hu, sub_right_inj] at hSkew; exact Prod.ext (g.injective hSkew) hu
/-- `skewModelEquiv` preserves introspectiveness. -/
theorem isIntrospective_skewModelEquiv {N : RelationalModel Ag P W} (hN : N.IsIntrospective)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b : Ag) : (N.skewModelEquiv g b).IsIntrospective :=
  fun a ↦ ⟨⟨fun x ↦ (N.mem_skewModelEquiv_rel_iff g b a).2 ⟨fun _ ↦ rfl, fun _ ↦ rfl,
      hN.refl a x.1⟩⟩, ⟨fun _ _ hxy ↦ (N.mem_skewModelEquiv_rel_iff g b a).2
      ⟨fun h ↦ (hxy.1 h).symm, fun h ↦ (hxy.2.1 h).symm, hN.symm hxy.2.2⟩⟩,
    ⟨fun _ _ _ hxy hyz ↦ (N.mem_skewModelEquiv_rel_iff g b a).2 ⟨fun h ↦ (hxy.1 h).trans
      (hyz.1 h), fun h ↦ (hxy.2.1 h).trans (hyz.2.1 h), hN.trans hxy.2.2 hyz.2.2⟩⟩⟩

end RelationalModel

/-! ### Skew Belief Frames and Models -/

namespace RelationalBeliefFrame

variable {Ag W : Type*}

/-- The skew relational belief frame $\tilde{\mathcal{F}}$ on $W \times G$ for `F`, `g`, `b`. -/
def skewBeliefFrame (F : RelationalBeliefFrame Ag W) (G : Type*) [AddGroup G]
    (g : W → G) (b : Ag) : RelationalBeliefFrame Ag (W × G) where
  toRelationalFrame := F.toRelationalFrame.skewFrame G g b
  isIntrospective := F.toRelationalFrame.isIntrospective_skewFrame F.isIntrospective G g b
  bel := skewRel F.bel g b
  bel_sub_rel _ _ h := ⟨h.1, h.2.1, F.bel_sub_rel _ h.2.2⟩
  bel_serial a x :=
    let ⟨_, hw'⟩ := F.bel_serial a x.1; let ⟨y, hy, _⟩ := skewRel_back F.bel g b a x hw'; ⟨y, hy⟩
  bel_const a x y hxy := by
    ext z; have hconst := Set.ext_iff.1 (F.bel_const a hxy.2.2) z.1
    simp only [SetRel.mem_succ_iff, mem_skewRel_iff] at hconst ⊢
    exact and_congr (imp_congr_right fun hab ↦ by rw [hxy.1 hab])
      (and_congr (imp_congr_right fun hab ↦ by rw [hxy.2.1 hab]) hconst)
/-- The underlying `RelationalFrame` of `F.skewBeliefFrame G g b`. -/
@[simp, grind =] theorem skewBeliefFrame_toRelationalFrame (F : RelationalBeliefFrame Ag W)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) :
    (F.skewBeliefFrame G g b).toRelationalFrame = F.toRelationalFrame.skewFrame G g b := rfl
/-- Definitional expansion of `(F.skewBeliefFrame G g b).rel`. -/
theorem skewBeliefFrame_rel_def (F : RelationalBeliefFrame Ag W) (G : Type*) [AddGroup G]
    (g : W → G) (b a : Ag) : (F.skewBeliefFrame G g b).rel a = skewRel F.rel g b a := rfl
/-- The belief relation of `F.skewBeliefFrame G g b` is `skewRel F.bel g b`. -/
@[simp, grind =] theorem skewBeliefFrame_bel (F : RelationalBeliefFrame Ag W) (G : Type*)
    [AddGroup G] (g : W → G) (b : Ag) : (F.skewBeliefFrame G g b).bel = skewRel F.bel g b := rfl
/-- If `g : W → G` is injective and $\exists a \neq b$, then `F.skewBeliefFrame G g b` is
proper. -/
theorem isProper_skewBeliefFrame (F : RelationalBeliefFrame Ag W) {G : Type*} [AddGroup G]
    {g : W → G} {b : Ag} (hg : Function.Injective g) (hAg : ∃ a : Ag, a ≠ b) :
    (F.skewBeliefFrame G g b).IsProper := F.toRelationalFrame.isProper_skewFrame hg hAg

end RelationalBeliefFrame

namespace RelationalBeliefModel

variable {Ag P W : Type*}

/-- The skew relational belief model $\tilde{\mathcal{N}}$ on $W \times G$ for `N`, `g`, `b`. -/
def skewBeliefModel (N : RelationalBeliefModel Ag P W) (G : Type*) [AddGroup G] (g : W → G)
    (b : Ag) : RelationalBeliefModel Ag P (W × G) :=
  ⟨N.toRelationalBeliefFrame.skewBeliefFrame G g b, fun p ↦ {x : W × G | x.1 ∈ N.val p}⟩
/-- The underlying `RelationalBeliefFrame` of `N.skewBeliefModel G g b`. -/
@[simp, grind =] theorem skewBeliefModel_toRelationalBeliefFrame
    (N : RelationalBeliefModel Ag P W) (G : Type*) [AddGroup G] (g : W → G) (b : Ag) :
    (N.skewBeliefModel G g b).toRelationalBeliefFrame =
      N.toRelationalBeliefFrame.skewBeliefFrame G g b := rfl
/-- Definitional expansion of `(N.skewBeliefModel G g b).rel`. -/
theorem skewBeliefModel_rel_def (N : RelationalBeliefModel Ag P W) (G : Type*) [AddGroup G]
    (g : W → G) (b a : Ag) : (N.skewBeliefModel G g b).rel a = skewRel N.rel g b a := rfl
/-- Definitional expansion of `(N.skewBeliefModel G g b).bel`. -/
theorem skewBeliefModel_bel_def (N : RelationalBeliefModel Ag P W) (G : Type*) [AddGroup G]
    (g : W → G) (b a : Ag) : (N.skewBeliefModel G g b).bel a = skewRel N.bel g b a := rfl
/-- The valuation of `N.skewBeliefModel G g b` pulls back `N.val` along `Prod.fst`. -/
@[simp, grind =] theorem skewBeliefModel_val (N : RelationalBeliefModel Ag P W) (G : Type*)
    [AddGroup G] (g : W → G) (b : Ag) (p : P) :
    (N.skewBeliefModel G g b).val p = {x : W × G | x.1 ∈ N.val p} := rfl
/-- Projection `Prod.fst` is a bounded morphism from `N.skewBeliefModel G g b` to `N`. -/
theorem isBoundedMorphism_fst_skewBeliefModel (N : RelationalBeliefModel Ag P W) (G : Type*)
    [AddGroup G] (g : W → G) (b : Ag) : IsBoundedMorphism (N.skewBeliefModel G g b) N Prod.fst :=
  ⟨fun _ _ ↦ Iff.rfl, fun a ↦ isFrameBoundedMorphism_fst_skewRel N.rel g b a,
    fun a ↦ isFrameBoundedMorphism_fst_skewRel N.bel g b a⟩
/-- Satisfaction in `N.skewBeliefModel G g b` at `(w, u)` agrees with `N` at `w`. -/
@[simp, grind =] theorem satisfies_skewBeliefModel_iff (N : RelationalBeliefModel Ag P W)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) (w : W) (u : G) (φ : Formula Ag P) :
    (N.skewBeliefModel G g b).Satisfies (w, u) φ ↔ N.Satisfies w φ :=
  (N.isBoundedMorphism_fst_skewBeliefModel G g b).satisfies_iff (w, u) φ
/-- Validity in `N.skewBeliefModel G g b` is equivalent to validity in `N`. -/
theorem valid_skewBeliefModel_iff (N : RelationalBeliefModel Ag P W)
    (G : Type*) [AddGroup G] (g : W → G) (b : Ag) (φ : Formula Ag P) :
    (N.skewBeliefModel G g b).Valid φ ↔ N.Valid φ :=
  (N.isBoundedMorphism_fst_skewBeliefModel G g b).valid_iff_of_surjective
    (RelationalModel.surjective_fst_skewModel G) φ
/-- If `g : W → G` is injective and $\exists a \neq b$, then `N.skewBeliefModel G g b` is
proper. -/
theorem isProper_skewBeliefModel (N : RelationalBeliefModel Ag P W) {G : Type*} [AddGroup G]
    {g : W → G} {b : Ag} (hg : Function.Injective g) (hAg : ∃ a : Ag, a ≠ b) :
    (N.skewBeliefModel G g b).IsProper :=
  N.toRelationalBeliefFrame.isProper_skewBeliefFrame hg hAg

/-- The $W \times W$ skew relational belief model for a bijection $g : W \simeq G$ and agent
$b \in Ag$. -/
def skewBeliefModelEquiv (N : RelationalBeliefModel Ag P W) {G : Type*} [AddGroup G]
    (g : W ≃ G) (b : Ag) : RelationalBeliefModel Ag P (W × W) where
  toRelationalFrame := (N.toRelationalModel.skewModelEquiv g b).toRelationalFrame
  isIntrospective := N.toRelationalModel.isIntrospective_skewModelEquiv N.isIntrospective g b
  bel a := {p | (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.2.1) ∧
    (a ≠ b → p.1.2 = p.2.2) ∧ p.1.1 ~[N.bel a] p.2.1}
  bel_sub_rel _ _ h := ⟨h.1, h.2.1, N.bel_sub_rel _ h.2.2⟩
  bel_serial a x := by
    obtain ⟨w', hw'⟩ := N.bel_serial a x.1; by_cases hab : a = b
    · subst hab; exact ⟨(w', g.symm (g x.2 - g x.1 + g w')),
        ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h, hw'⟩⟩
    · exact ⟨(w', x.2), ⟨fun h ↦ absurd h hab, fun _ ↦ rfl, hw'⟩⟩
  bel_const a x y hxy := by
    ext z; have hconst := Set.ext_iff.1 (N.bel_const a hxy.2.2) z.1
    simp only [SetRel.mem_succ_iff, Set.mem_ofPred_eq] at hconst ⊢
    exact and_congr (imp_congr_right fun h ↦ by rw [hxy.1 h])
      (and_congr (imp_congr_right fun h ↦ by rw [hxy.2.1 h]) hconst)
  val p := {x : W × W | x.1 ∈ N.val p}
/-- Definitional expansion of `(N.skewBeliefModelEquiv g b).toRelationalFrame`. -/
theorem skewBeliefModelEquiv_toRelationalFrame_def (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b : Ag) : (N.skewBeliefModelEquiv g b).toRelationalFrame
      = (N.toRelationalModel.skewModelEquiv g b).toRelationalFrame := rfl
/-- Definitional expansion of `(N.skewBeliefModelEquiv g b).rel`. -/
theorem skewBeliefModelEquiv_rel_def (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b a : Ag) :
    (N.skewBeliefModelEquiv g b).rel a = {p : (W × W) × (W × W) |
      (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.2.1) ∧ (a ≠ b → p.1.2 = p.2.2) ∧
      p.1.1 ~[N.rel a] p.2.1} := rfl
/-- Definitional expansion of `(N.skewBeliefModelEquiv g b).bel`. -/
theorem skewBeliefModelEquiv_bel_def (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b a : Ag) :
    (N.skewBeliefModelEquiv g b).bel a = {p : (W × W) × (W × W) |
      (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.2.1) ∧ (a ≠ b → p.1.2 = p.2.2) ∧
      p.1.1 ~[N.bel a] p.2.1} := rfl
/-- Membership characterization for `(N.skewBeliefModelEquiv g b).rel`. -/
@[simp, grind =] theorem mem_skewBeliefModelEquiv_rel_iff (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b a : Ag) {x y : W × W} :
    x ~[(N.skewBeliefModelEquiv g b).rel a] y ↔ (a = b → g x.2 - g x.1 = g y.2 - g y.1) ∧
      (a ≠ b → x.2 = y.2) ∧ x.1 ~[N.rel a] y.1 := Iff.rfl
/-- Membership characterization for `(N.skewBeliefModelEquiv g b).bel`. -/
@[simp, grind =] theorem mem_skewBeliefModelEquiv_bel_iff (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b a : Ag) {x y : W × W} :
    x ~[(N.skewBeliefModelEquiv g b).bel a] y ↔ (a = b → g x.2 - g x.1 = g y.2 - g y.1) ∧
      (a ≠ b → x.2 = y.2) ∧ x.1 ~[N.bel a] y.1 := Iff.rfl
/-- Valuation characterization for `N.skewBeliefModelEquiv g b`. -/
@[simp, grind =] theorem skewBeliefModelEquiv_val (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b : Ag) (p : P) :
    (N.skewBeliefModelEquiv g b).val p = {x : W × W | x.1 ∈ N.val p} := rfl
/-- Projection `Prod.fst : W × W → W` is a bounded morphism onto `N`. -/
theorem isBoundedMorphism_fst_skewBeliefModelEquiv (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b : Ag) :
    IsBoundedMorphism (N.skewBeliefModelEquiv g b) N Prod.fst :=
  ⟨fun _ _ ↦ Iff.rfl, (N.toRelationalModel.isBoundedMorphism_fst_skewModelEquiv g b).frame_rel,
    fun a ↦ ⟨fun _ _ h ↦ h.2.2, fun x w' hw' ↦ by
      by_cases hab : a = b
      · subst hab; exact ⟨(w', g.symm (g x.2 - g x.1 + g w')),
          (N.mem_skewBeliefModelEquiv_bel_iff g a a).2 ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h,
            hw'⟩, rfl⟩
      · exact ⟨(w', x.2), (N.mem_skewBeliefModelEquiv_bel_iff g b a).2
          ⟨fun h ↦ absurd h hab, fun _ ↦ rfl, hw'⟩, rfl⟩⟩⟩
/-- Satisfaction in `N.skewBeliefModelEquiv g b` at `(w, u)` agrees with `N` at `w`. -/
@[simp, grind =] theorem satisfies_skewBeliefModelEquiv_iff (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) (b : Ag) (w u : W) (φ : Formula Ag P) :
    (N.skewBeliefModelEquiv g b).Satisfies (w, u) φ ↔ N.Satisfies w φ :=
  (N.isBoundedMorphism_fst_skewBeliefModelEquiv g b).satisfies_iff (w, u) φ
/-- If there exists an agent $a \neq b$, then `N.skewBeliefModelEquiv g b` is proper. -/
theorem isProper_skewBeliefModelEquiv (N : RelationalBeliefModel Ag P W)
    {G : Type*} [AddGroup G] (g : W ≃ G) {b : Ag} (hAg : ∃ a : Ag, a ≠ b) :
    (N.skewBeliefModelEquiv g b).IsProper := N.toRelationalModel.isProper_skewModelEquiv g hAg

end RelationalBeliefModel

/-! ### Canonical Default Properizer and End-to-End Simplicial Translation -/

/-- Default additive group $W \to \mathbb{Z}$ into which any world type $W$ embeds injectively. -/
abbrev defaultWorldGroup (W : Type*) : Type _ := W → ℤ

/-- Canonical indicator injection $g : W \to (W \to \mathbb{Z})$ sending $w$ to its indicator. -/
noncomputable def defaultWorldInj {W : Type*} (w : W) : defaultWorldGroup W :=
  fun w' ↦ @ite ℤ (w' = w) (Classical.propDecidable (w' = w)) 1 0
/-- Definitional expansion of `defaultWorldInj`. -/
theorem defaultWorldInj_def {W : Type*} (w w' : W) :
    defaultWorldInj w w' = @ite ℤ (w' = w) (Classical.propDecidable (w' = w)) 1 0 := rfl
/-- The canonical indicator `defaultWorldInj w` takes value `1` at `w`. -/
@[simp, grind =] theorem defaultWorldInj_self {W : Type*} (w : W) : defaultWorldInj w w = 1 := by
  classical simp [defaultWorldInj_def]
/-- The canonical indicator `defaultWorldInj w` takes value `0` away from `w`. -/
theorem defaultWorldInj_of_ne {W : Type*} {w w' : W} (h : w' ≠ w) :
    defaultWorldInj w w' = 0 := by classical simp [defaultWorldInj_def, h]
/-- The canonical indicator map `defaultWorldInj : W → (W → ℤ)` is injective for any `W`. -/
theorem injective_defaultWorldInj (W : Type*) : Function.Injective (@defaultWorldInj W) := by
  intro w₁ w₂ hEq; have h := congrFun hEq w₁; by_contra hne
  rw [defaultWorldInj_self, defaultWorldInj_of_ne hne] at h; exact one_ne_zero h

universe u

namespace RelationalModel

variable {Ag P W : Type*}

/-- Canonical properization of an arbitrary relational model `N` with distinguished agent `b`. -/
noncomputable def properize (N : RelationalModel Ag P W) (b : Ag) :
    RelationalModel Ag P (W × defaultWorldGroup W) :=
  N.skewModel (defaultWorldGroup W) defaultWorldInj b
/-- Definitional expansion of `RelationalModel.properize`. -/
theorem properize_def (N : RelationalModel Ag P W) (b : Ag) :
    N.properize b = N.skewModel (defaultWorldGroup W) defaultWorldInj b := rfl
/-- Projection `Prod.fst` is a bounded morphism from `N.properize b` to `N`. -/
theorem isBoundedMorphism_fst_properize (N : RelationalModel Ag P W) (b : Ag) :
    IsBoundedMorphism (N.properize b) N Prod.fst :=
  N.isBoundedMorphism_fst_skewModel (defaultWorldGroup W) defaultWorldInj b
/-- If there exists an agent $a \neq b$, then `N.properize b` is proper. -/
theorem isProper_properize (N : RelationalModel Ag P W) {b : Ag} (hAg : ∃ a : Ag, a ≠ b) :
    (N.properize b).IsProper := N.isProper_skewModel (injective_defaultWorldInj W) hAg

/-- Projection `Prod.fst` is surjective on `N.properize b`. -/
theorem surjective_fst_properize :
    Function.Surjective (Prod.fst : W × defaultWorldGroup W → W) :=
  surjective_fst_skewModel (defaultWorldGroup W)
/-- `properize` preserves transitivity. -/
theorem isTrans_properize {N : RelationalModel Ag P W} (hN : N.IsTrans) (b : Ag) :
    (N.properize b).IsTrans :=
  N.isTrans_skewModel hN (defaultWorldGroup W) defaultWorldInj b
/-- `properize` preserves the Euclidean property. -/
theorem isEuclidean_properize {N : RelationalModel Ag P W} (hN : N.IsEuclidean) (b : Ag) :
    (N.properize b).IsEuclidean :=
  N.isEuclidean_skewModel hN (defaultWorldGroup W) defaultWorldInj b
/-- `properize` preserves seriality. -/
theorem isSerial_properize {N : RelationalModel Ag P W} (hN : N.IsSerial) (b : Ag) :
    (N.properize b).IsSerial :=
  N.isSerial_skewModel hN (defaultWorldGroup W) defaultWorldInj b
/-- `properize` preserves reflexivity. -/
theorem isRefl_properize {N : RelationalModel Ag P W} (hN : N.IsRefl) (b : Ag) :
    (N.properize b).IsRefl :=
  N.isRefl_skewModel hN (defaultWorldGroup W) defaultWorldInj b
/-- `properize` preserves symmetry. -/
theorem isSymm_properize {N : RelationalModel Ag P W} (hN : N.IsSymm) (b : Ag) :
    (N.properize b).IsSymm :=
  N.isSymm_skewModel hN (defaultWorldGroup W) defaultWorldInj b
/-- `properize` preserves introspectiveness. -/
theorem isIntrospective_properize {N : RelationalModel Ag P W} (hN : N.IsIntrospective) (b : Ag) :
    (N.properize b).IsIntrospective :=
  N.isIntrospective_skewModel hN (defaultWorldGroup W) defaultWorldInj b

/-- Theorem 4.5 (Theorem 2, Section 4, lines 659–669,
`AIML26Submission6.25.26.tex`, under `[Nontrivial Ag]`): for every relational model
$\mathcal{N} = (W, (R_a)_{a \in Ag}, v)$, there exist a proper relational model
$\tilde{\mathcal{N}}$ (on a world type in the same universe as $W$) and a surjective bounded
morphism $\pi : \tilde{\mathcal{N}} \to \mathcal{N}$; moreover, if $\mathcal{N}$ is transitive
(respectively, Euclidean, serial, reflexive, symmetric), then so is $\tilde{\mathcal{N}}$. -/
theorem exists_proper_surjective_boundedMorphism {Ag P : Type*} {W : Type u} [Nontrivial Ag]
    (N : RelationalModel Ag P W) :
    ∃ (W' : Type u) (N' : RelationalModel Ag P W') (π : W' → W),
      N'.IsProper ∧ Function.Surjective π ∧ N'.IsBoundedMorphism N π ∧
        (N.IsTrans → N'.IsTrans) ∧ (N.IsEuclidean → N'.IsEuclidean) ∧
        (N.IsSerial → N'.IsSerial) ∧ (N.IsRefl → N'.IsRefl) ∧ (N.IsSymm → N'.IsSymm) := by
  obtain ⟨b, a, hab⟩ := exists_pair_ne Ag
  refine ⟨W × defaultWorldGroup W, N.properize b, Prod.fst, N.isProper_properize ⟨a, hab.symm⟩,
    surjective_fst_properize, N.isBoundedMorphism_fst_properize b,
    fun h ↦ N.isTrans_properize h b, fun h ↦ N.isEuclidean_properize h b,
    fun h ↦ N.isSerial_properize h b, fun h ↦ N.isRefl_properize h b,
    fun h ↦ N.isSymm_properize h b⟩

end RelationalModel

namespace RelationalBeliefModel

variable {Ag P W : Type*}

/-- Canonical properization of an arbitrary `RelationalBeliefModel` `N` with agent `b`. -/
noncomputable def properize (N : RelationalBeliefModel Ag P W) (b : Ag) :
    RelationalBeliefModel Ag P (W × defaultWorldGroup W) :=
  N.skewBeliefModel (defaultWorldGroup W) defaultWorldInj b
/-- Definitional expansion of `RelationalBeliefModel.properize`. -/
theorem properize_def (N : RelationalBeliefModel Ag P W) (b : Ag) :
    N.properize b = N.skewBeliefModel (defaultWorldGroup W) defaultWorldInj b := rfl
/-- Projection `Prod.fst` is a bounded morphism from `N.properize b` to `N`. -/
theorem isBoundedMorphism_fst_properize (N : RelationalBeliefModel Ag P W) (b : Ag) :
    IsBoundedMorphism (N.properize b) N Prod.fst :=
  N.isBoundedMorphism_fst_skewBeliefModel (defaultWorldGroup W) defaultWorldInj b
/-- If there exists an agent $a \neq b$, then `N.properize b` is proper. -/
theorem isProper_properize (N : RelationalBeliefModel Ag P W) {b : Ag} (hAg : ∃ a : Ag, a ≠ b) :
    (N.properize b).IsProper := N.isProper_skewBeliefModel (injective_defaultWorldInj W) hAg
/-- Generalization of Theorem 4.5 to relational models for introspective
knowledge and belief (Section 3, lines 493 & 715, and Section 5, Theorem 5.1 / Theorem 3
`\label{Thm:Comp}`, lines 881–918 of `AIML26Submission6.25.26.tex`): under `[Nontrivial Ag]`,
every `RelationalBeliefModel` admits a proper `RelationalBeliefModel` (in the same universe as $W$)
and a surjective bounded morphism onto it. -/
theorem exists_proper_surjective_boundedMorphism {Ag P : Type*} {W : Type u} [Nontrivial Ag]
    (N : RelationalBeliefModel Ag P W) :
    ∃ (W' : Type u) (N' : RelationalBeliefModel Ag P W') (π : W' → W),
      N'.IsProper ∧ Function.Surjective π ∧ N'.IsBoundedMorphism N π := by
  obtain ⟨b, a, hab⟩ := exists_pair_ne Ag
  exact ⟨W × defaultWorldGroup W, N.properize b, Prod.fst, N.isProper_properize ⟨a, hab.symm⟩,
    RelationalModel.surjective_fst_properize, N.isBoundedMorphism_fst_properize b⟩
/-- End-to-end satisfaction equivalence from `N` to `SimplicialBeliefModel` via `properize`. -/
theorem satisfies_properize_toSimplicialBeliefModel_iff (N : RelationalBeliefModel Ag P W)
    {b : Ag} (hAg : ∃ a : Ag, a ≠ b) (φ : Formula Ag P) (w : W) : N.Satisfies w φ ↔
      (N.properize b).toSimplicialBeliefModel.Satisfies ((N.properize b).worldFacet (w, 0)) φ :=
  by rw [← (N.properize b).satisfies_toSimplicialBeliefModel_iff (N.isProper_properize hAg)
    φ (w, 0)]; exact ((N.isBoundedMorphism_fst_properize b).satisfies_iff (w, 0) φ).symm
/-- End-to-end validity equivalence from `N` to `SimplicialBeliefModel` via `properize`. -/
theorem valid_properize_toSimplicialBeliefModel_iff (N : RelationalBeliefModel Ag P W)
    {b : Ag} (hAg : ∃ a : Ag, a ≠ b) (φ : Formula Ag P) :
    N.Valid φ ↔ (N.properize b).toSimplicialBeliefModel.Valid φ := by
  rw [← (N.properize b).valid_toSimplicialBeliefModel_iff (N.isProper_properize hAg) φ]
  exact (N.valid_skewBeliefModel_iff (defaultWorldGroup W) defaultWorldInj b φ).symm

end RelationalBeliefModel

end Papers.arxiv_2512_14647

end

public section

namespace Papers.arxiv_2512_14647

/-! ### Finite Skew Model Specialization (Section 4, Propositions 4.2–4.3, lines 586–595) -/

namespace RelationalModel

/-- The finite skew relational model $\tilde{\mathcal{N}}$ on $W \times W$ obtained from a
finite model `N` by identifying $W \simeq \mathrm{Fin}\, |W| \simeq \mathrm{ZMod}\, |W|$
(`AIML26Submission6.25.26.tex`, Section 4, lines 552–595). -/
noncomputable def finiteSkewModel {Ag P W : Type*} [Fintype W]
    (N : RelationalModel Ag P W) (b : Ag) : RelationalModel Ag P (W × W) :=
  have : NeZero (Fintype.card W) := ⟨(Fintype.card_pos_iff.mpr N.nonempty_world).ne'⟩
  N.skewModelEquiv ((Fintype.equivFin W).trans (ZMod.finEquiv (Fintype.card W)).toEquiv) b

/-- Valuation characterization for `N.finiteSkewModel b`. -/
@[simp, grind =] theorem finiteSkewModel_val {Ag P W : Type*} [Fintype W]
    (N : RelationalModel Ag P W) (b : Ag) (p : P) :
    (N.finiteSkewModel b).val p = {x : W × W | x.1 ∈ N.val p} := by
  have : NeZero (Fintype.card W) := ⟨(Fintype.card_pos_iff.mpr N.nonempty_world).ne'⟩
  rfl

/-- Proposition 4.2 (Proposition 4, Section 4, lines 586–591 of `AIML26Submission6.25.26.tex`):
if there exists an agent $a \neq b$, then `N.finiteSkewModel b` is proper. -/
theorem isProper_finiteSkewModel {Ag P W : Type*} [Fintype W]
    (N : RelationalModel Ag P W) {b : Ag} (hAg : ∃ a : Ag, a ≠ b) :
    (N.finiteSkewModel b).IsProper := by
  have : NeZero (Fintype.card W) := ⟨(Fintype.card_pos_iff.mpr N.nonempty_world).ne'⟩
  exact N.isProper_skewModelEquiv
    ((Fintype.equivFin W).trans (ZMod.finEquiv (Fintype.card W)).toEquiv) hAg

/-- Proposition 4.3 (Proposition 5, Section 4, lines 593–595 of `AIML26Submission6.25.26.tex`):
projection to the first coordinate `Prod.fst : W × W → W` is a bounded morphism from
`N.finiteSkewModel b` to `N`. -/
theorem isBoundedMorphism_fst_finiteSkewModel {Ag P W : Type*} [Fintype W]
    (N : RelationalModel Ag P W) (b : Ag) :
    IsBoundedMorphism (N.finiteSkewModel b) N Prod.fst := by
  have : NeZero (Fintype.card W) := ⟨(Fintype.card_pos_iff.mpr N.nonempty_world).ne'⟩
  exact N.isBoundedMorphism_fst_skewModelEquiv
    ((Fintype.equivFin W).trans (ZMod.finEquiv (Fintype.card W)).toEquiv) b

/-- Satisfaction in `N.finiteSkewModel b` at `(w, u)` agrees with `N` at `w`. -/
@[simp, grind =] theorem satisfies_finiteSkewModel_iff {Ag P W : Type*} [Fintype W]
    (N : RelationalModel Ag P W) (b : Ag) (w u : W) (φ : EpistemicFormula Ag P) :
    (N.finiteSkewModel b).Satisfies (w, u) φ ↔ N.Satisfies w φ :=
  (N.isBoundedMorphism_fst_finiteSkewModel b).satisfies_iff (w, u) φ

/-- Validity in `N.finiteSkewModel b` is equivalent to validity in `N`. -/
theorem valid_finiteSkewModel_iff {Ag P W : Type*} [Fintype W]
    (N : RelationalModel Ag P W) (b : Ag) (φ : EpistemicFormula Ag P) :
    (N.finiteSkewModel b).Valid φ ↔ N.Valid φ :=
  (N.isBoundedMorphism_fst_finiteSkewModel b).valid_iff_of_surjective
    (fun w ↦ ⟨(w, w), rfl⟩) φ

/-- `finiteSkewModel` preserves introspectiveness. -/
theorem isIntrospective_finiteSkewModel {Ag P W : Type*} [Fintype W]
    {N : RelationalModel Ag P W} (hN : N.IsIntrospective) (b : Ag) :
    (N.finiteSkewModel b).IsIntrospective := by
  have : NeZero (Fintype.card W) := ⟨(Fintype.card_pos_iff.mpr N.nonempty_world).ne'⟩
  exact N.isIntrospective_skewModelEquiv hN
    ((Fintype.equivFin W).trans (ZMod.finEquiv (Fintype.card W)).toEquiv) b

end RelationalModel

end Papers.arxiv_2512_14647

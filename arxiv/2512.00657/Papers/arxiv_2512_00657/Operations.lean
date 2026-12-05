module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Tiago M. L. de Veras, Ruy
   J. G. B. de Queiroz, Anjolina G. de Oliveira, "Computational Paths Form a Weak ω-Groupoid",
   arXiv:2512.00657, https://arxiv.org/abs/2512.00657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00657.Cells

/-!
# Groupoid Operations, Globular Identities, and Higher Contractibility

Bundled source/target maps, identity, composition, inverse, whiskering, globular identities,
and derived contractibility at all dimensions (`arXiv:2512.00657`, Sections 3.6, 4, and 5):

## Main definitions

* `Papers.arxiv_2512_00657.cellSrc` and `Papers.arxiv_2512_00657.cellTgt`: Source and
  target boundary maps `Cell (n + 1) A → Cell n A` at every dimension `n : ℕ`.
* `Papers.arxiv_2512_00657.cellId`, `Papers.arxiv_2512_00657.cellComp`, and
  `Papers.arxiv_2512_00657.cellInv`: Identity, composition, and inverse operations on
  bundled cells at every dimension `n : ℕ` (`main.tex:686-795`).
* `Papers.arxiv_2512_00657.cellWhiskerLeft`, `Papers.arxiv_2512_00657.cellWhiskerRight`,
  and `Papers.arxiv_2512_00657.cellHcomp`: Bundled whiskering and horizontal composition on
  2-cells (`main.tex:1006-1033`).
* `Papers.arxiv_2512_00657.computationalPathGlobularSet`: The globular set of computational
  paths on an arbitrary type `A`.

## Main results

* `Papers.arxiv_2512_00657.src_cellId`, `tgt_cellId`, `src_cellComp`, `tgt_cellComp`,
  `src_cellInv`, `tgt_cellInv`: Boundary lemmas for identity, composition, and inverse
  (`main.tex:709-715, 748-754, 785-791`).
* `Papers.arxiv_2512_00657.globular_src_src` and `globular_tgt_src`: The globular identities
  at all dimensions `n ≥ 0` (`main.tex:804-837`, Theorem `thm:globular`).
* `Papers.arxiv_2512_00657.contractibility_ge_three`: Batanin-style contractibility at all
  dimensions `≥ 3`, derived from the canonicity constructors `can` (`main.tex:635-657`,
  Theorem `thm:contractibility`).
-/

namespace Papers.arxiv_2512_00657

public section

universe u

/-! ### Source and Target Maps Across All Dimensions -/

/-- Source map `src : Cell (n + 1) A → Cell n A` (`main.tex:383, 406, 816-835`). -/
@[expose]
def cellSrc {A : Type u} : (n : ℕ) → Cell (n + 1) A → Cell n A
  | 0, f => f.src
  | 1, ⟨b, _⟩ => ⟨b.ptSrc, b.ptTgt, b.srcPath⟩
  | _ + 2, ⟨⟨b, x, _⟩, _⟩ => ⟨b, x⟩

/-- Target map `tgt : Cell (n + 1) A → Cell n A` (`main.tex:384, 407, 816-835`). -/
@[expose]
def cellTgt {A : Type u} : (n : ℕ) → Cell (n + 1) A → Cell n A
  | 0, f => f.tgt
  | 1, ⟨b, _⟩ => ⟨b.ptSrc, b.ptTgt, b.tgtPath⟩
  | _ + 2, ⟨⟨b, _, y⟩, _⟩ => ⟨b, y⟩

@[simp]
theorem cellSrc_zero_mk {A : Type u} {a b : A} (p : Path a b) :
    cellSrc 0 (⟨a, b, p⟩ : Cell 1 A) = a :=
  rfl

@[simp]
theorem cellTgt_zero_mk {A : Type u} {a b : A} (p : Path a b) :
    cellTgt 0 (⟨a, b, p⟩ : Cell 1 A) = b :=
  rfl

@[simp]
theorem cellSrc_one_mk {A : Type u} {a b : A} {p q : Path a b} (d : Cell2 p q) :
    cellSrc 1 (⟨⟨a, b, p, q⟩, d⟩ : Cell 2 A) = ⟨a, b, p⟩ :=
  rfl

@[simp]
theorem cellTgt_one_mk {A : Type u} {a b : A} {p q : Path a b} (d : Cell2 p q) :
    cellTgt 1 (⟨⟨a, b, p, q⟩, d⟩ : Cell 2 A) = ⟨a, b, q⟩ :=
  rfl

@[simp]
theorem cellSrc_higher_mk {A : Type u} (k : ℕ) {b : (higherLevel A k).Base}
    {x y : (higherLevel A k).Elem b} (c : Deriv ((higherLevel A k).StepRel b) x y) :
    cellSrc (k + 2) (⟨⟨b, x, y⟩, c⟩ : Cell (k + 3) A) = ⟨b, x⟩ :=
  rfl

@[simp]
theorem cellTgt_higher_mk {A : Type u} (k : ℕ) {b : (higherLevel A k).Base}
    {x y : (higherLevel A k).Elem b} (c : Deriv ((higherLevel A k).StepRel b) x y) :
    cellTgt (k + 2) (⟨⟨b, x, y⟩, c⟩ : Cell (k + 3) A) = ⟨b, y⟩ :=
  rfl

/-! ### Section 4.1: Identity Operation and Source/Target Lemma (`main.tex:686-719`) -/

/-- Identity operation `id_n : Cell n A → Cell (n + 1) A` at every dimension `n : ℕ`
(`main.tex:686-707`, Definitions: Identity at dimensions 1, 2, and `n ≥ 3`). -/
@[expose]
def cellId {A : Type u} : (n : ℕ) → Cell n A → Cell (n + 1) A
  | 0, a => ⟨a, a, .refl a⟩
  | 1, ⟨a, b, p⟩ => ⟨⟨a, b, p, p⟩, .refl p⟩
  | _ + 2, ⟨b, x⟩ => ⟨⟨b, x, x⟩, .refl x⟩

/-- Source of an identity cell equals the original cell (`main.tex:709-715`, Lemma: Identity
source/target). -/
theorem src_cellId {A : Type u} (n : ℕ) (c : Cell n A) :
    cellSrc n (cellId n c) = c := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- Target of an identity cell equals the original cell (`main.tex:709-715`, Lemma: Identity
source/target). -/
theorem tgt_cellId {A : Type u} (n : ℕ) (c : Cell n A) :
    cellTgt n (cellId n c) = c := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-! ### Section 4.2: Composition Operation and Source/Target Lemma (`main.tex:725-758`) -/

/-- Composition of composable `(n + 1)`-cells at every dimension `n : ℕ`
(`main.tex:725-746`, Definitions: Composition at dimensions 1, 2, and `n ≥ 3`). -/
@[expose]
def cellComp {A : Type u} :
    (n : ℕ) → (f g : Cell (n + 1) A) → cellTgt n f = cellSrc n g → Cell (n + 1) A
  | 0, ⟨a, b, p⟩, ⟨_, c, q⟩, h =>
    (fun {b' : A} (q : Path b' c) (h : b = b') ↦
      match h with
      | rfl => (⟨a, c, .trans p q⟩ : Cell 1 A)) q h
  | 1, ⟨⟨a₁, b₁, p₁, q₁⟩, d₁⟩, ⟨⟨_, _, _, _⟩, d₂⟩, h =>
    (fun {a₂ b₂ : A} {p₂ q₂ : Path a₂ b₂} (d₂ : Cell2 p₂ q₂)
        (h : (⟨a₁, b₁, q₁⟩ : Cell1 A) = ⟨a₂, b₂, p₂⟩) ↦
      match h with
      | rfl => (⟨⟨a₁, b₁, p₁, q₂⟩, .comp d₁ d₂⟩ : Cell 2 A)) d₂ h
  | k + 2, ⟨⟨b₁, x₁, y₁⟩, c₁⟩, ⟨⟨_, _, _⟩, c₂⟩, h =>
    (fun {b₂ : (higherLevel A k).Base} {x₂ y₂ : (higherLevel A k).Elem b₂}
        (c₂ : Deriv ((higherLevel A k).StepRel b₂) x₂ y₂)
        (h : (⟨b₁, y₁⟩ : Σ b : (higherLevel A k).Base, (higherLevel A k).Elem b) = ⟨b₂, x₂⟩) ↦
      match h with
      | rfl => (⟨⟨b₁, x₁, y₂⟩, .comp c₁ c₂⟩ : Cell (k + 3) A)) c₂ h

@[simp]
theorem cellComp_zero_mk {A : Type u} {a b c : A} (p : Path a b) (q : Path b c)
    (h : cellTgt 0 (⟨a, b, p⟩ : Cell 1 A) = cellSrc 0 ⟨b, c, q⟩) :
    cellComp 0 (⟨a, b, p⟩ : Cell 1 A) ⟨b, c, q⟩ h = ⟨a, c, .trans p q⟩ :=
  rfl

@[simp]
theorem cellComp_one_mk {A : Type u} {a b : A} {p q r : Path a b}
    (d₁ : Cell2 p q) (d₂ : Cell2 q r)
    (h : cellTgt 1 (⟨⟨a, b, p, q⟩, d₁⟩ : Cell 2 A) = cellSrc 1 ⟨⟨a, b, q, r⟩, d₂⟩) :
    cellComp 1 (⟨⟨a, b, p, q⟩, d₁⟩ : Cell 2 A) ⟨⟨a, b, q, r⟩, d₂⟩ h =
      ⟨⟨a, b, p, r⟩, .comp d₁ d₂⟩ :=
  rfl

@[simp]
theorem cellComp_higher_mk {A : Type u} (k : ℕ) {b : (higherLevel A k).Base}
    {x y z : (higherLevel A k).Elem b}
    (c₁ : Deriv ((higherLevel A k).StepRel b) x y)
    (c₂ : Deriv ((higherLevel A k).StepRel b) y z)
    (h : cellTgt (k + 2) (⟨⟨b, x, y⟩, c₁⟩ : Cell (k + 3) A) = cellSrc (k + 2) ⟨⟨b, y, z⟩, c₂⟩) :
    cellComp (k + 2) (⟨⟨b, x, y⟩, c₁⟩ : Cell (k + 3) A) ⟨⟨b, y, z⟩, c₂⟩ h =
      ⟨⟨b, x, z⟩, .comp c₁ c₂⟩ :=
  rfl

/-- Source of a composite cell equals the source of the first cell (`main.tex:748-754`,
Lemma: Composition source/target). -/
theorem src_cellComp {A : Type u} (n : ℕ) (f g : Cell (n + 1) A)
    (h : cellTgt n f = cellSrc n g) :
    cellSrc n (cellComp n f g h) = cellSrc n f := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    rcases g with ⟨b', c, q⟩
    cases h
    rfl
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a₁, b₁, p₁, q₁⟩, d₁⟩
      rcases g with ⟨⟨a₂, b₂, p₂, q₂⟩, d₂⟩
      dsimp only [cellSrc, cellTgt] at h
      cases h
      rfl
    | succ k =>
      rcases f with ⟨⟨b₁, x₁, y₁⟩, c₁⟩
      rcases g with ⟨⟨b₂, x₂, y₂⟩, c₂⟩
      dsimp only [cellSrc, cellTgt] at h
      cases h
      rfl

/-- Target of a composite cell equals the target of the second cell (`main.tex:748-754`,
Lemma: Composition source/target). -/
theorem tgt_cellComp {A : Type u} (n : ℕ) (f g : Cell (n + 1) A)
    (h : cellTgt n f = cellSrc n g) :
    cellTgt n (cellComp n f g h) = cellTgt n g := by
  cases n with
  | zero =>
    rcases f with ⟨a, b, p⟩
    rcases g with ⟨b', c, q⟩
    cases h
    rfl
  | succ m =>
    cases m with
    | zero =>
      rcases f with ⟨⟨a₁, b₁, p₁, q₁⟩, d₁⟩
      rcases g with ⟨⟨a₂, b₂, p₂, q₂⟩, d₂⟩
      dsimp only [cellSrc, cellTgt] at h
      cases h
      rfl
    | succ k =>
      rcases f with ⟨⟨b₁, x₁, y₁⟩, c₁⟩
      rcases g with ⟨⟨b₂, x₂, y₂⟩, c₂⟩
      dsimp only [cellSrc, cellTgt] at h
      cases h
      rfl

/-! ### Section 4.3: Inverse Operation and Source/Target Lemma (`main.tex:762-795`) -/

/-- Inverse operation on `(n + 1)`-cells at every dimension `n : ℕ`
(`main.tex:762-783`, Definitions: Inverse at dimensions 1, 2, and `n ≥ 3`). -/
@[expose]
def cellInv {A : Type u} : (n : ℕ) → Cell (n + 1) A → Cell (n + 1) A
  | 0, ⟨a, b, p⟩ => ⟨b, a, .symm p⟩
  | 1, ⟨⟨a, b, p, q⟩, d⟩ => ⟨⟨a, b, q, p⟩, .inv d⟩
  | _ + 2, ⟨⟨b, x, y⟩, c⟩ => ⟨⟨b, y, x⟩, .inv c⟩

/-- Source of an inverse cell equals the target of the original cell (`main.tex:785-791`,
Lemma: Inverse source/target). -/
theorem src_cellInv {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    cellSrc n (cellInv n f) = cellTgt n f := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- Target of an inverse cell equals the source of the original cell (`main.tex:785-791`,
Lemma: Inverse source/target). -/
theorem tgt_cellInv {A : Type u} (n : ℕ) (f : Cell (n + 1) A) :
    cellTgt n (cellInv n f) = cellSrc n f := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-! ### Section 5: Globular Identities (`main.tex:804-837`, Theorem `thm:globular`) -/

/-- First globular identity `src(src(c)) = src(tgt(c))` for all `n ≥ 0` and `c : Cell (n + 2) A`
(`main.tex:808`, Theorem `thm:globular`). -/
theorem globular_src_src {A : Type u} (n : ℕ) (c : Cell (n + 2) A) :
    cellSrc n (cellSrc (n + 1) c) = cellSrc n (cellTgt (n + 1) c) := by
  cases n with
  | zero =>
    rcases c with ⟨⟨a, b, p, q⟩, d⟩
    rfl
  | succ m =>
    cases m with
    | zero =>
      rcases c with ⟨⟨⟨a, b, p, q⟩, d₁, d₂⟩, α⟩
      rfl
    | succ k =>
      rcases c with ⟨⟨⟨b, x, y⟩, c₁, c₂⟩, α⟩
      rfl

/-- Second globular identity `tgt(src(c)) = tgt(tgt(c))` for all `n ≥ 0` and `c : Cell (n + 2) A`
(`main.tex:809`, Theorem `thm:globular`). -/
theorem globular_tgt_src {A : Type u} (n : ℕ) (c : Cell (n + 2) A) :
    cellTgt n (cellSrc (n + 1) c) = cellTgt n (cellTgt (n + 1) c) := by
  cases n with
  | zero =>
    rcases c with ⟨⟨a, b, p, q⟩, d⟩
    rfl
  | succ m =>
    cases m with
    | zero =>
      rcases c with ⟨⟨⟨a, b, p, q⟩, d₁, d₂⟩, α⟩
      rfl
    | succ k =>
      rcases c with ⟨⟨⟨b, x, y⟩, c₁, c₂⟩, α⟩
      rfl

/-- The globular set formed by computational paths on an arbitrary type `A`
(`main.tex:314-321, 804-837`). -/
@[expose]
def computationalPathGlobularSet (A : Type u) : GlobularSet.{u} where
  Cell := fun n ↦ Cell n A
  src := cellSrc
  tgt := cellTgt
  globular_src := globular_src_src
  globular_tgt := globular_tgt_src

/-! ### Section 3.6: Derived Contractibility at Dimensions `≥ 3` (`main.tex:635-657`) -/

private theorem eq_of_parallel_cell2 {A : Type u}
    {a₁ b₁ a₂ b₂ : A} {p₁ q₁ : Path a₁ b₁} {p₂ q₂ : Path a₂ b₂}
    (hs : (⟨a₁, b₁, p₁⟩ : Cell1 A) = ⟨a₂, b₂, p₂⟩)
    (ht : (⟨a₁, b₁, q₁⟩ : Cell1 A) = ⟨a₂, b₂, q₂⟩) :
    (⟨a₁, b₁, p₁, q₁⟩ : ParallelPaths A) = ⟨a₂, b₂, p₂, q₂⟩ := by
  cases hs
  injection ht with _ _ hq
  cases hq
  rfl

private theorem eq_of_parallel_higher {L : HigherLevel.{u}}
    {b₁ b₂ : L.Base} {x₁ y₁ : L.Elem b₁} {x₂ y₂ : L.Elem b₂}
    (hs : (⟨b₁, x₁⟩ : Σ b : L.Base, L.Elem b) = ⟨b₂, x₂⟩)
    (ht : (⟨b₁, y₁⟩ : Σ b : L.Base, L.Elem b) = ⟨b₂, y₂⟩) :
    (⟨b₁, x₁, y₁⟩ : L.next.Base) = ⟨b₂, x₂, y₂⟩ := by
  cases hs
  injection ht with _ hy
  cases hy
  rfl

private def contractAtLevel {L : HigherLevel.{u}}
    (c₁ c₂ : Σ b : L.Base, L.Elem b) (hb : c₁.1 = c₂.1) :
    { χ : Σ bp : L.next.Base, L.next.Elem bp //
      (⟨χ.1.1, χ.1.2.1⟩ : Σ b : L.Base, L.Elem b) = c₁ ∧
      (⟨χ.1.1, χ.1.2.2⟩ : Σ b : L.Base, L.Elem b) = c₂ } := by
  rcases c₁ with ⟨b₁, x₁⟩
  rcases c₂ with ⟨b₂, x₂⟩
  dsimp only at hb
  cases hb
  exact ⟨⟨⟨b₁, x₁, x₂⟩, L.canon b₁ x₁ x₂⟩, rfl, rfl⟩

/-- Contractibility at dimension `≥ 3` (`main.tex:635-657`, Theorem `thm:contractibility`):
for any `n ≥ 0` (so dimension `n + 2 ≥ 2`) and any two parallel `(n + 2)`-cells `c₁, c₂`
sharing their source and target, there exists an explicit `(n + 3)`-cell `χ` from `c₁` to `c₂`,
derived from canonicity via `χ(c₁, c₂) := can(c₁) ∘ inv(can(c₂))`. -/
def contractibility_ge_three {A : Type u} (n : ℕ) (c₁ c₂ : Cell (n + 2) A)
    (hs : cellSrc (n + 1) c₁ = cellSrc (n + 1) c₂)
    (ht : cellTgt (n + 1) c₁ = cellTgt (n + 1) c₂) :
    { χ : Cell (n + 3) A // cellSrc (n + 2) χ = c₁ ∧ cellTgt (n + 2) χ = c₂ } := by
  cases n with
  | zero =>
    rcases c₁ with ⟨⟨a₁, b₁, p₁, q₁⟩, d₁⟩
    rcases c₂ with ⟨⟨a₂, b₂, p₂, q₂⟩, d₂⟩
    exact contractAtLevel (L := higherLevel A 0) ⟨⟨a₁, b₁, p₁, q₁⟩, d₁⟩ ⟨⟨a₂, b₂, p₂, q₂⟩, d₂⟩
      (eq_of_parallel_cell2 hs ht)
  | succ k =>
    rcases c₁ with ⟨⟨b₁, x₁, y₁⟩, e₁⟩
    rcases c₂ with ⟨⟨b₂, x₂, y₂⟩, e₂⟩
    exact contractAtLevel (L := higherLevel A (k + 1)) ⟨⟨b₁, x₁, y₁⟩, e₁⟩ ⟨⟨b₂, x₂, y₂⟩, e₂⟩
      (eq_of_parallel_higher hs ht)

/-! ### Section 6.1: Bundled Whiskering and Horizontal Composition (`main.tex:1006-1033`) -/

/-- Bundled left whiskering of a 2-cell `α` by a composable 1-cell `h` (`main.tex:1030`). -/
@[expose]
def cellWhiskerLeft {A : Type u} :
    (h : Cell 1 A) → (α : Cell 2 A) → cellTgt 0 h = cellSrc 0 (cellSrc 1 α) → Cell 2 A
  | ⟨z, a, hp⟩, ⟨⟨_, b, _, _⟩, d⟩, hc =>
    (fun {a' : A} {f f' : Path a' b} (d : Cell2 f f') (hc : a = a') ↦
      match hc with
      | rfl => (⟨⟨z, b, .trans hp f, .trans hp f'⟩, d.whiskerLeft hp⟩ : Cell 2 A)) d hc

/-- Bundled right whiskering of a 2-cell `α` by a composable 1-cell `g` (`main.tex:1029`). -/
@[expose]
def cellWhiskerRight {A : Type u} :
    (α : Cell 2 A) → (g : Cell 1 A) → cellTgt 0 (cellSrc 1 α) = cellSrc 0 g → Cell 2 A
  | ⟨⟨a, b, f, f'⟩, d⟩, ⟨_, c, gp⟩, hc =>
    (fun {b' : A} (gp : Path b' c) (hc : b = b') ↦
      match hc with
      | rfl => (⟨⟨a, c, .trans f gp, .trans f' gp⟩, d.whiskerRight gp⟩ : Cell 2 A)) gp hc

@[simp]
theorem cellWhiskerLeft_mk {A : Type u} {z a b : A} (h : Path z a)
    {f f' : Path a b} (α : Cell2 f f')
    (hc : cellTgt 0 (⟨z, a, h⟩ : Cell 1 A) =
      cellSrc 0 (cellSrc 1 (⟨⟨a, b, f, f'⟩, α⟩ : Cell 2 A))) :
    cellWhiskerLeft (⟨z, a, h⟩ : Cell 1 A) ⟨⟨a, b, f, f'⟩, α⟩ hc =
      ⟨⟨z, b, .trans h f, .trans h f'⟩, α.whiskerLeft h⟩ :=
  rfl

@[simp]
theorem cellWhiskerRight_mk {A : Type u} {a b c : A} {f f' : Path a b}
    (α : Cell2 f f') (g : Path b c)
    (hc : cellTgt 0 (cellSrc 1 (⟨⟨a, b, f, f'⟩, α⟩ : Cell 2 A)) =
      cellSrc 0 (⟨b, c, g⟩ : Cell 1 A)) :
    cellWhiskerRight (⟨⟨a, b, f, f'⟩, α⟩ : Cell 2 A) ⟨b, c, g⟩ hc =
      ⟨⟨a, c, .trans f g, .trans f' g⟩, α.whiskerRight g⟩ :=
  rfl

/-- Source of a bundled left-whiskered 2-cell. -/
theorem src_cellWhiskerLeft {A : Type u} (h : Cell 1 A) (α : Cell 2 A)
    (hc : cellTgt 0 h = cellSrc 0 (cellSrc 1 α)) :
    cellSrc 1 (cellWhiskerLeft h α hc) = cellComp 0 h (cellSrc 1 α) hc := by
  rcases h with ⟨z, a, hp⟩
  rcases α with ⟨⟨a', b, f, f'⟩, d⟩
  dsimp only [cellSrc, cellTgt] at hc
  cases hc
  rfl

/-- Target of a bundled left-whiskered 2-cell. -/
theorem tgt_cellWhiskerLeft {A : Type u} (h : Cell 1 A) (α : Cell 2 A)
    (hc : cellTgt 0 h = cellSrc 0 (cellSrc 1 α)) :
    cellTgt 1 (cellWhiskerLeft h α hc) =
      cellComp 0 h (cellTgt 1 α) (hc.trans (globular_src_src 0 α)) := by
  rcases h with ⟨z, a, hp⟩
  rcases α with ⟨⟨a', b, f, f'⟩, d⟩
  dsimp only [cellSrc, cellTgt] at hc
  cases hc
  rfl

/-- Source of a bundled right-whiskered 2-cell. -/
theorem src_cellWhiskerRight {A : Type u} (α : Cell 2 A) (g : Cell 1 A)
    (hc : cellTgt 0 (cellSrc 1 α) = cellSrc 0 g) :
    cellSrc 1 (cellWhiskerRight α g hc) = cellComp 0 (cellSrc 1 α) g hc := by
  rcases α with ⟨⟨a, b, f, f'⟩, d⟩
  rcases g with ⟨b', c, gp⟩
  dsimp only [cellSrc, cellTgt] at hc
  cases hc
  rfl

/-- Target of a bundled right-whiskered 2-cell. -/
theorem tgt_cellWhiskerRight {A : Type u} (α : Cell 2 A) (g : Cell 1 A)
    (hc : cellTgt 0 (cellSrc 1 α) = cellSrc 0 g) :
    cellTgt 1 (cellWhiskerRight α g hc) =
      cellComp 0 (cellTgt 1 α) g ((globular_tgt_src 0 α).symm.trans hc) := by
  rcases α with ⟨⟨a, b, f, f'⟩, d⟩
  rcases g with ⟨b', c, gp⟩
  dsimp only [cellSrc, cellTgt] at hc
  cases hc
  rfl

/-- Bundled horizontal composition `α ⋆_h β := whiskerRight(α, src β) ∘ whiskerLeft(tgt α, β)`
(`main.tex:1006-1023`, Definition `def:hcomp`). -/
@[expose]
def cellHcomp {A : Type u} (α β : Cell 2 A)
    (hc : cellTgt 0 (cellSrc 1 α) = cellSrc 0 (cellSrc 1 β)) : Cell 2 A :=
  let h₁ : cellTgt 0 (cellTgt 1 α) = cellSrc 0 (cellSrc 1 β) :=
    (globular_tgt_src 0 α).symm.trans hc
  cellComp 1 (cellWhiskerRight α (cellSrc 1 β) hc) (cellWhiskerLeft (cellTgt 1 α) β h₁)
    ((tgt_cellWhiskerRight α (cellSrc 1 β) hc).trans
      (src_cellWhiskerLeft (cellTgt 1 α) β h₁).symm)

end

end Papers.arxiv_2512_00657
